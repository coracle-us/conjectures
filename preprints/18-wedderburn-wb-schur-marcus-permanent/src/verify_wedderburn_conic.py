import argparse
import struct
import time
import numpy as np
import scipy.sparse as sp


def load_sdp(path: str):
    with open(path, "rb") as f:
        m, n_orb, n_blks = struct.unpack("<iii", f.read(12))
        (c_scale,) = struct.unpack("<d", f.read(8))
        c_orig = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()
        c_norm = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()
        cnt = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()

        dims = []
        rows_list = []
        cols_scs_list = []
        cols_cla_list = []
        vals_list = []
        off = 0
        # Cache scs_to_cla lookup per dim
        cla_map_cache = {}
        for _ in range(n_blks):
            dim, nnz_b = struct.unpack("<ii", f.read(8))
            dims.append(dim)
            sv_dim = dim * (dim + 1) // 2
            if nnz_b > 0:
                sidx = np.frombuffer(f.read(4 * nnz_b), dtype=np.int32)
                oids = np.frombuffer(f.read(4 * nnz_b), dtype=np.int32)
                vals = np.frombuffer(f.read(8 * nnz_b), dtype=np.float64)
                rows_list.append(oids)
                cols_scs_list.append(sidx.astype(np.int64) + off)
                if dim not in cla_map_cache:
                    # scs lower-tri col-major (i >= j) -> clarabel upper-tri col-major (row=j <= col=i)
                    mp = np.empty(sv_dim, dtype=np.int32)
                    k = 0
                    for j in range(dim):
                        for i in range(j, dim):
                            mp[k] = i * (i + 1) // 2 + j
                            k += 1
                    cla_map_cache[dim] = mp
                cidx = cla_map_cache[dim][sidx]
                cols_cla_list.append(cidx.astype(np.int64) + off)
                vals_list.append(vals.copy())
            off += sv_dim

    rows = np.concatenate(rows_list)
    cols_scs = np.concatenate(cols_scs_list)
    cols_cla = np.concatenate(cols_cla_list)
    vals = np.concatenate(vals_list)
    A_scs = sp.csc_matrix((vals, (rows, cols_scs)), shape=(n_orb, off))
    A_cla = sp.csc_matrix((vals, (rows, cols_cla)), shape=(n_orb, off))
    return m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, off, A_scs, A_cla


def _svec_cache_for_dim(d: int, cache: dict):
    if d not in cache:
        j_arr, i_arr = np.triu_indices(d)
        is_off = i_arr != j_arr
        unpack_scale = np.where(is_off, 1.0 / np.sqrt(2.0), 1.0)
        pack_scale = np.where(is_off, np.sqrt(2.0), 1.0)
        cache[d] = (i_arr, j_arr, unpack_scale, pack_scale)
    return cache[d]


def min_eig_svec_scs(x_vec: np.ndarray, dims: list[int]) -> float:
    cache = {}
    off = 0
    min_ev = float("inf")
    for d in dims:
        sv = d * (d + 1) // 2
        blk = x_vec[off : off + sv]
        off += sv
        if d == 1:
            ev = float(blk[0])
        else:
            i_arr, j_arr, unpack_scale, _ = _svec_cache_for_dim(d, cache)
            M = np.zeros((d, d), dtype=np.float64)
            scaled = blk * unpack_scale
            M[i_arr, j_arr] = scaled
            M[j_arr, i_arr] = scaled
            ev = float(np.linalg.eigvalsh(M)[0])
        if ev < min_ev:
            min_ev = ev
    return min_ev


def project_psd_svec_scs(x_vec: np.ndarray, dims: list[int]):
    cache = {}
    x_plus = np.empty_like(x_vec)
    off = 0
    min_ev = float("inf")
    n_neg_eigs = 0
    for d in dims:
        sv = d * (d + 1) // 2
        blk = x_vec[off : off + sv]
        if d == 1:
            v = float(blk[0])
            if v < min_ev:
                min_ev = v
            if v < -1e-12:
                n_neg_eigs += 1
            x_plus[off] = max(v, 0.0)
        else:
            i_arr, j_arr, unpack_scale, pack_scale = _svec_cache_for_dim(d, cache)
            M = np.zeros((d, d), dtype=np.float64)
            scaled = blk * unpack_scale
            M[i_arr, j_arr] = scaled
            M[j_arr, i_arr] = scaled
            w, V = np.linalg.eigh(M)
            if w[0] < min_ev:
                min_ev = float(w[0])
            n_neg_eigs += int(np.sum(w < -1e-12))
            if w[0] < 0.0:
                wp = np.maximum(w, 0.0)
                M_pos = (V * wp) @ V.T
                x_plus[off : off + sv] = M_pos[i_arr, j_arr] * pack_scale
            else:
                x_plus[off : off + sv] = blk
        off += sv
    psd_dist = float(np.linalg.norm(x_vec - x_plus))
    return x_plus, min_ev, n_neg_eigs, psd_dist


def run_scs(A_mat, c_norm, dims, n_orb, n_sv, c_scale, indirect: bool, max_iters: int, tol: float, normalize: bool, save_x: str | None):
    import scs

    t0 = time.time()
    A_full = sp.vstack([A_mat, -sp.eye(n_sv, format="csc")], format="csc")
    b_full = np.concatenate([c_norm, np.zeros(n_sv, dtype=np.float64)])
    obj_c = np.zeros(n_sv, dtype=np.float64)
    cone = {"z": n_orb, "s": dims}
    data = {"A": A_full, "b": b_full, "c": obj_c}
    ls = scs.LinearSolver.CPU_INDIRECT if indirect else scs.LinearSolver.QDLDL
    sol = scs.solve(
        data,
        cone,
        linear_solver=ls,
        max_iters=max_iters,
        eps_abs=tol,
        eps_rel=tol,
        eps_infeas=min(tol, 1e-6),
        normalize=normalize,
        verbose=True,
    )
    dt = time.time() - t0
    info = sol["info"]
    status = info["status"]
    print(f"[SCS] status={status} time={dt:.2f}s iters={info['iter']} pres={info['res_pri']:.3e} dres={info['res_dual']:.3e} gap={info['gap']:.3e} res_infeas={info['res_infeas']:.3e}")
    x = sol.get("x")
    y = sol.get("y")
    if x is not None and np.any(x) and np.isfinite(x).all():
        if save_x:
            np.save(save_x, x)
            print(f"  [SCS x] saved {save_x} ({x.nbytes / (1024.0 * 1024.0):.2f} MB)")
        r = A_mat @ x - c_norm
        rel_res = float(np.linalg.norm(r))
        max_abs = float(np.max(np.abs(r)) * c_scale)
        x_plus, min_ev, n_neg_eigs, psd_dist = project_psd_svec_scs(x, dims)
        r_psd = A_mat @ x_plus - c_norm
        rel_res_psd = float(np.linalg.norm(r_psd))
        max_abs_psd = float(np.max(np.abs(r_psd)) * c_scale)
        print(f"  [SCS x]     ||Ax-c||_2={rel_res:.3e} max_abs={max_abs:.3e} min_eig={min_ev:+.3e} n_neg_eigs={n_neg_eigs}")
        print(f"  [SCS x_PSD] ||Ax+-c||_2={rel_res_psd:.3e} max_abs_psd={max_abs_psd:.3e} psd_dist={psd_dist:.3e}")
    if y is not None and len(y) >= n_orb:
        y_eq = y[:n_orb]
        if np.isfinite(y_eq).all():
            yn = float(np.linalg.norm(y_eq))
            yc = float(np.dot(y_eq, c_norm) / yn) if yn > 0 else 0.0
            Aty = A_mat.T @ (y_eq / yn) if yn > 0 else A_mat.T @ y_eq
            min_ev_dual = min_eig_svec_scs(Aty, dims)
            min_ev_dual_neg = min_eig_svec_scs(-Aty, dims)
            print(f"  [SCS y_eq] ||y_eq||={yn:.3e} <y_hat,c>={yc:+.6e} min_eig(A*(y_hat))={min_ev_dual:+.6e} min_eig(A*(-y_hat))={min_ev_dual_neg:+.6e}")


def run_clarabel(A_cla, c_norm, dims, n_orb, n_sv, c_scale):
    import clarabel

    t0 = time.time()
    P = sp.csc_matrix((n_sv, n_sv), dtype=np.float64)
    q = np.zeros(n_sv, dtype=np.float64)
    A_full = sp.vstack([A_cla, -sp.eye(n_sv, format="csc")], format="csc")
    b_full = np.concatenate([c_norm, np.zeros(n_sv, dtype=np.float64)])
    cones = [clarabel.ZeroConeT(n_orb)] + [clarabel.PSDTriangleConeT(d) for d in dims]
    settings = clarabel.DefaultSettings()
    settings.verbose = True
    solver = clarabel.DefaultSolver(P, q, A_full, b_full, cones, settings)
    sol = solver.solve()
    dt = time.time() - t0
    print(f"[Clarabel] status={sol.status} time={dt:.2f}s iters={sol.iterations}")
    x = np.array(sol.x) if sol.x is not None else None
    if x is not None and len(x) == n_sv and np.any(x):
        r = A_cla @ x - c_norm
        rel_res = float(np.linalg.norm(r))
        max_abs = float(np.max(np.abs(r)) * c_scale)
        # Convert upper triangle clarabel x to lower-tri scs order or check directly
        print(f"  [Clarabel x] ||Ax-c||_2={rel_res:.3e} max_abs={max_abs:.3e}")
    z = np.array(sol.z) if sol.z is not None else None
    if z is not None and len(z) >= n_orb:
        z_eq = z[:n_orb]
        zn = float(np.linalg.norm(z_eq))
        if zn > 0:
            zc = float(np.dot(z_eq, c_norm) / zn)
            print(f"  [Clarabel z_eq] ||z_eq||={zn:.3e} <z_hat,c>={zc:+.6e}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sdp")
    ap.add_argument("--solver", choices=["scs", "clarabel", "both"], default="scs")
    ap.add_argument("--indirect", action="store_true")
    ap.add_argument("--max-iters", type=int, default=2500)
    ap.add_argument("--tol", type=float, default=1e-5)
    ap.add_argument("--no-normalize", action="store_true")
    ap.add_argument("--save-x", type=str, default=None)
    args = ap.parse_args()

    t0 = time.time()
    m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, n_sv, A_scs, A_cla = load_sdp(args.sdp)
    print(f"Loaded {args.sdp}: m={m} n_orb={n_orb} n_blks={n_blks} n_svec={n_sv} nnz={A_scs.nnz} max_dim={max(dims)} ({time.time()-t0:.2f}s)")

    if args.solver in ("clarabel", "both"):
        run_clarabel(A_cla, c_norm, dims, n_orb, n_sv, c_scale)
    if args.solver in ("scs", "both"):
        run_scs(A_scs, c_norm, dims, n_orb, n_sv, c_scale, args.indirect, args.max_iters, args.tol, not args.no_normalize, args.save_x)


if __name__ == "__main__":
    main()
