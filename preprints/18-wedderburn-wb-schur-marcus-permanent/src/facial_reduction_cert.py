import argparse
import struct
import time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from verify_wedderburn_conic import _svec_cache_for_dim, load_sdp, min_eig_svec_scs, project_psd_svec_scs


def load_sdp_per_block(path: str):
    """Load raw per-block lower-tri column-major svec triples without flattening A."""
    with open(path, "rb") as f:
        m, n_orb, n_blks = struct.unpack("<iii", f.read(12))
        (c_scale,) = struct.unpack("<d", f.read(8))
        c_orig = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()
        c_norm = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()
        cnt = np.frombuffer(f.read(8 * n_orb), dtype=np.float64).copy()
        blocks = []
        for _ in range(n_blks):
            dim, nnz_b = struct.unpack("<ii", f.read(8))
            if nnz_b > 0:
                sidx = np.frombuffer(f.read(4 * nnz_b), dtype=np.int32).copy()
                oids = np.frombuffer(f.read(4 * nnz_b), dtype=np.int32).copy()
                vals = np.frombuffer(f.read(8 * nnz_b), dtype=np.float64).copy()
            else:
                sidx = np.zeros(0, dtype=np.int32)
                oids = np.zeros(0, dtype=np.int32)
                vals = np.zeros(0, dtype=np.float64)
            blocks.append((dim, sidx, oids, vals))
    return m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, blocks


def solve_clarabel_raw_m3(A_cla, c_norm, dims, n_orb, n_sv):
    import clarabel

    P = sp.csc_matrix((n_sv, n_sv), dtype=np.float64)
    q = np.zeros(n_sv, dtype=np.float64)
    A_full = sp.vstack([A_cla, -sp.eye(n_sv, format="csc")], format="csc")
    b_full = np.concatenate([c_norm, np.zeros(n_sv, dtype=np.float64)])
    cones = [clarabel.ZeroConeT(n_orb)] + [clarabel.PSDTriangleConeT(d) for d in dims]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    sol = clarabel.DefaultSolver(P, q, A_full, b_full, cones, settings).solve()
    x_cla = np.array(sol.x, dtype=np.float64)
    # Convert upper-tri clarabel svec to lower-tri scs svec
    x_scs = np.empty_like(x_cla)
    off = 0
    for d in dims:
        sv = d * (d + 1) // 2
        blk_c = x_cla[off : off + sv]
        if d == 1:
            x_scs[off] = blk_c[0]
        else:
            j_arr, i_arr = np.triu_indices(d)
            cidx = i_arr * (i_arr + 1) // 2 + j_arr
            x_scs[off : off + sv] = blk_c[cidx]
        off += sv
    return x_scs, str(sol.status)


def unpack_block_mats_and_eigs(x_vec: np.ndarray, dims: list[int]):
    cache = {}
    off = 0
    eigs_all = []
    block_spectra = []
    for d in dims:
        sv = d * (d + 1) // 2
        blk = x_vec[off : off + sv]
        off += sv
        if d == 1:
            v = float(blk[0])
            w = np.array([v], dtype=np.float64)
            V = np.ones((1, 1), dtype=np.float64)
        else:
            i_arr, j_arr, unpack_scale, _ = _svec_cache_for_dim(d, cache)
            M = np.zeros((d, d), dtype=np.float64)
            sc = blk * unpack_scale
            M[i_arr, j_arr] = sc
            M[j_arr, i_arr] = sc
            w, V = np.linalg.eigh(M)
        eigs_all.append(w)
        block_spectra.append((d, w, V))
    return np.concatenate(eigs_all), block_spectra


def truncate_svec(block_spectra, tau: float) -> np.ndarray:
    cache = {}
    parts = []
    for d, w, V in block_spectra:
        if d == 1:
            parts.append(np.array([w[0] if w[0] >= tau else 0.0], dtype=np.float64))
        else:
            i_arr, j_arr, _, pack_scale = _svec_cache_for_dim(d, cache)
            keep = w >= tau
            if not np.any(keep):
                parts.append(np.zeros(d * (d + 1) // 2, dtype=np.float64))
            else:
                Vk = V[:, keep]
                wk = w[keep]
                M = (Vk * wk) @ Vk.T
                parts.append(M[i_arr, j_arr] * pack_scale)
    return np.concatenate(parts)


def cmd_audit(sdp_path: str, x_npy: str | None, taus: list[float]):
    m, n_orb, n_blks, c_scale, _, c_norm, _, dims, n_sv, A_scs, A_cla = load_sdp(sdp_path)
    if x_npy:
        x_vec = np.load(x_npy)
    else:
        x_vec, st = solve_clarabel_raw_m3(A_cla, c_norm, dims, n_orb, n_sv)
        print(f"Clarabel bootstrap for {sdp_path}: status={st}")

    evals, block_spectra = unpack_block_mats_and_eigs(x_vec, dims)
    n_tot = len(evals)
    bins = [
        ("(< -1e-7)", int(np.sum(evals < -1e-7))),
        ("[-1e-7, 1e-9]", int(np.sum((evals >= -1e-7) & (evals <= 1e-9)))),
        ("(1e-9, 1e-7]", int(np.sum((evals > 1e-9) & (evals <= 1e-7)))),
        ("(1e-7, 1e-5]", int(np.sum((evals > 1e-7) & (evals <= 1e-5)))),
        ("(1e-5, 1e-3]", int(np.sum((evals > 1e-5) & (evals <= 1e-3)))),
        ("(> 1e-3)", int(np.sum(evals > 1e-3))),
    ]
    print(f"=== AUDIT {sdp_path} (m={m}, n_orb={n_orb}, blks={n_blks}, n_svec={n_sv}, sum_d={n_tot}) ===")
    print("  eig_bins: " + " | ".join(f"{k}:{v}" for k, v in bins))
    print(f"  min_eig={evals.min():+.3e} max_eig={evals.max():+.3e}")
    for tau in taus:
        x_tr = truncate_svec(block_spectra, tau)
        r = A_scs @ x_tr - c_norm
        rel_res = float(np.linalg.norm(r))
        max_abs = float(np.max(np.abs(r)) * c_scale)
        act_blks = 0
        sum_r = 0
        max_r = 0
        red_sv = 0
        for _, w, _ in block_spectra:
            rb = int(np.sum(w >= tau))
            if rb > 0:
                act_blks += 1
                sum_r += rb
                if rb > max_r:
                    max_r = rb
                red_sv += rb * (rb + 1) // 2
        print(
            f"  tau={tau:.0e} | act_blks={act_blks}/{n_blks} | sum_r={sum_r} | max_r={max_r} | red_svec={red_sv} ({100.0*red_sv/n_sv:.1f}%) | ||Ax_tr-c||_2={rel_res:.3e} | max_abs={max_abs:.3e}"
        )


def reduce_sdp_by_spectrum(blocks, n_orb: int, block_spectra, tau: float):
    """Exact orthogonal facial projection E_red = V_b^T E_b V_b on kept eigenspace {lambda >= tau}."""
    cache = {}
    kept_info = []  # (orig_b, d, r, V_b)
    rows_l, cols_scs_l, cols_cla_l, vals_l = [], [], [], []
    red_dims = []
    off = 0
    for b_idx, (dim, sidx, oids, vals) in enumerate(blocks):
        _, w, V = block_spectra[b_idx]
        keep = w >= tau
        r = int(np.sum(keep))
        if r == 0:
            continue
        Vk = np.ascontiguousarray(V[:, keep], dtype=np.float64)
        kept_info.append((b_idx, dim, r, Vk))
        red_dims.append(r)
        sv_r = r * (r + 1) // 2

        if r == dim:
            # Orthogonal full-rank rotation preserves Frobenius norm; use V_b = I_d directly!
            kept_info[-1] = (b_idx, dim, r, None)
            if len(vals) > 0:
                rows_l.append(oids)
                cols_scs_l.append(sidx.astype(np.int64) + off)
                j_arr, i_arr = np.triu_indices(r)
                mp = i_arr * (i_arr + 1) // 2 + j_arr
                cols_cla_l.append(mp[sidx].astype(np.int64) + off)
                vals_l.append(vals)
            off += sv_r
            continue

        if len(vals) == 0:
            off += sv_r
            continue

        # Build batched symmetric d x d slices per unique orbit present in block b_idx
        order = np.argsort(oids, kind="mergesort")
        s_oids = oids[order]
        s_sidx = sidx[order]
        s_vals = vals[order]
        uniq_oids, starts = np.unique(s_oids, return_index=True)
        ends = np.append(starts[1:], len(s_oids))

        i_d, j_d, unpack_d, _ = _svec_cache_for_dim(dim, cache)
        i_r, j_r, _, pack_r = _svec_cache_for_dim(r, cache)
        j_r_u, i_r_u = np.triu_indices(r)
        cla_mp_r = i_r_u * (i_r_u + 1) // 2 + j_r_u

        CHUNK = 256
        n_u = len(uniq_oids)
        for c0 in range(0, n_u, CHUNK):
            c1 = min(c0 + CHUNK, n_u)
            k_c = c1 - c0
            M_batch = np.zeros((k_c, dim, dim), dtype=np.float64)
            for idx_u in range(k_c):
                p0 = starts[c0 + idx_u]
                p1 = ends[c0 + idx_u]
                si = s_sidx[p0:p1]
                sv_u = s_vals[p0:p1] * unpack_d[si]
                ii = i_d[si]
                jj = j_d[si]
                M_batch[idx_u, ii, jj] = sv_u
                M_batch[idx_u, jj, ii] = sv_u
            # V_k^T @ M_batch @ V_k -> (k_c, r, r)
            tmp = M_batch @ Vk
            M_red = np.einsum("ai,kib->kab", Vk.T, tmp)
            sv_mat = M_red[:, i_r, j_r] * pack_r[None, :]
            nz_k, nz_s = np.nonzero(np.abs(sv_mat) > 1e-13)
            if len(nz_k) > 0:
                rows_l.append(uniq_oids[c0 + nz_k].astype(np.int32))
                cols_scs_l.append(nz_s.astype(np.int64) + off)
                cols_cla_l.append(cla_mp_r[nz_s].astype(np.int64) + off)
                vals_l.append(sv_mat[nz_k, nz_s])
        off += sv_r

    rows = np.concatenate(rows_l)
    cols_scs = np.concatenate(cols_scs_l)
    cols_cla = np.concatenate(cols_cla_l)
    vals = np.concatenate(vals_l)
    A_red_scs = sp.csc_matrix((vals, (rows, cols_scs)), shape=(n_orb, off))
    A_red_cla = sp.csc_matrix((vals, (rows, cols_cla)), shape=(n_orb, off))
    return kept_info, red_dims, off, A_red_scs, A_red_cla


def lift_reduced_x(x_red: np.ndarray, kept_info, orig_dims: list[int], orig_n_sv: int) -> np.ndarray:
    cache = {}
    x_lift = np.zeros(orig_n_sv, dtype=np.float64)
    orig_offs = np.zeros(len(orig_dims), dtype=np.int64)
    cur = 0
    for b, d in enumerate(orig_dims):
        orig_offs[b] = cur
        cur += d * (d + 1) // 2

    off_r = 0
    for b_idx, dim, r, Vk in kept_info:
        sv_r = r * (r + 1) // 2
        blk_r = x_red[off_r : off_r + sv_r]
        off_r += sv_r
        o_off = orig_offs[b_idx]
        if Vk is None:
            x_lift[o_off : o_off + sv_r] = blk_r
        else:
            if r == 1:
                Mr = np.array([[blk_r[0]]], dtype=np.float64)
            else:
                ir, jr, ur, _ = _svec_cache_for_dim(r, cache)
                Mr = np.zeros((r, r), dtype=np.float64)
                sc = blk_r * ur
                Mr[ir, jr] = sc
                Mr[jr, ir] = sc
            M_orig = (Vk @ Mr) @ Vk.T
            if dim == 1:
                x_lift[o_off] = M_orig[0, 0]
            else:
                id_, jd_, _, pd_ = _svec_cache_for_dim(dim, cache)
                x_lift[o_off : o_off + dim * (dim + 1) // 2] = M_orig[id_, jd_] * pd_
    return x_lift


def build_identity_svec(dims: list[int], upper: bool = False) -> np.ndarray:
    n_sv = sum(d * (d + 1) // 2 for d in dims)
    sid = np.zeros(n_sv, dtype=np.float64)
    off = 0
    for d in dims:
        for j in range(d):
            idx = (j * (j + 1) // 2 + j) if upper else (j * d - j * (j - 1) // 2 + 0)
            sid[off + idx] = 1.0
        off += d * (d + 1) // 2
    return sid


def cmd_certify_margin(sdp_path: str, x_npy: str | None, tau: float | None, solver_name: str, tol: float, max_iters: int, save_lift: str | None):
    t0 = time.time()
    m, n_orb, n_blks, c_scale, _, c_norm, _, dims, n_sv, A_scs, A_cla = load_sdp(sdp_path)

    if tau is not None:
        _, _, _, _, _, _, _, blocks = load_sdp_per_block(sdp_path)
        if x_npy:
            x_init = np.load(x_npy)
        else:
            x_init, st = solve_clarabel_raw_m3(A_cla, c_norm, dims, n_orb, n_sv)
            print(f"Clarabel bootstrap: {st}")
        _, block_spectra = unpack_block_mats_and_eigs(x_init, dims)
        t_red = time.time()
        kept_info, red_dims, red_sv, A_red_scs, A_red_cla = reduce_sdp_by_spectrum(blocks, n_orb, block_spectra, tau)
        print(
            f"Facial reduction tau={tau:.0e}: blks {n_blks}->{len(red_dims)}, max_dim {max(dims)}->{max(red_dims)}, n_svec {n_sv}->{red_sv}, nnz {A_scs.nnz}->{A_red_scs.nnz} ({time.time()-t_red:.2f}s)"
        )
    else:
        kept_info = [(b, d, d, None) for b, d in enumerate(dims)]
        red_dims, red_sv, A_red_scs, A_red_cla = dims, n_sv, A_scs, A_cla
        print(f"No facial reduction (full {sdp_path}): blks={len(red_dims)}, n_svec={red_sv}")

    # Solve max t s.t. A_red x = c, x - t*I in S_+, 0 <= t <= 1
    if solver_name == "clarabel":
        import clarabel

        sid = build_identity_svec(red_dims, upper=True)
        # Vars z = [x (red_sv), t (1)]
        P = sp.csc_matrix((red_sv + 1, red_sv + 1), dtype=np.float64)
        q = np.zeros(red_sv + 1, dtype=np.float64)
        q[-1] = -1.0
        row_eq = sp.hstack([A_red_cla, sp.csc_matrix((n_orb, 1), dtype=np.float64)], format="csc")
        row_box = sp.csc_matrix(
            ([-1.0, 1.0], ([0, 1], [red_sv, red_sv])),
            shape=(2, red_sv + 1),
            dtype=np.float64,
        )
        row_psd = sp.hstack([-sp.eye(red_sv, format="csc"), sp.csc_matrix(sid[:, None])], format="csc")
        A_full = sp.vstack([row_eq, row_box, row_psd], format="csc")
        b_full = np.concatenate([c_norm, np.array([0.0, 1.0]), np.zeros(red_sv, dtype=np.float64)])
        cones = [clarabel.ZeroConeT(n_orb), clarabel.NonnegativeConeT(2)] + [
            clarabel.PSDTriangleConeT(d) for d in red_dims
        ]
        settings = clarabel.DefaultSettings()
        settings.verbose = True
        settings.tol_feas = tol
        settings.tol_gap_abs = tol
        settings.tol_gap_rel = tol
        sol = clarabel.DefaultSolver(P, q, A_full, b_full, cones, settings).solve()
        status = str(sol.status)
        z = np.array(sol.x, dtype=np.float64) if sol.x is not None else None
        if z is not None and len(z) == red_sv + 1 and np.isfinite(z).all():
            x_cla_r = z[:red_sv]
            t_sol = float(z[-1])
            x_sol = np.empty_like(x_cla_r)
            off = 0
            for d in red_dims:
                sv = d * (d + 1) // 2
                bc = x_cla_r[off : off + sv]
                if d == 1:
                    x_sol[off] = bc[0]
                else:
                    ja, ia = np.triu_indices(d)
                    x_sol[off : off + sv] = bc[ia * (ia + 1) // 2 + ja]
                off += sv
        else:
            x_sol, t_sol = None, float("nan")
        print(f"[Clarabel margin] status={status} time={time.time()-t0:.2f}s iters={sol.iterations} t*={t_sol:+.6e}")
    else:
        import scs

        sid = build_identity_svec(red_dims, upper=False)
        row_eq = sp.hstack([A_red_scs, sp.csc_matrix((n_orb, 1), dtype=np.float64)], format="csc")
        row_box = sp.csc_matrix(
            ([-1.0, 1.0], ([0, 1], [red_sv, red_sv])),
            shape=(2, red_sv + 1),
            dtype=np.float64,
        )
        row_psd = sp.hstack([-sp.eye(red_sv, format="csc"), sp.csc_matrix(sid[:, None])], format="csc")
        A_full = sp.vstack([row_eq, row_box, row_psd], format="csc")
        b_full = np.concatenate([c_norm, np.array([0.0, 1.0]), np.zeros(red_sv, dtype=np.float64)])
        c_obj = np.zeros(red_sv + 1, dtype=np.float64)
        c_obj[-1] = -1.0
        cone = {"z": n_orb, "l": 2, "s": red_dims}
        sol = scs.solve(
            {"A": A_full, "b": b_full, "c": c_obj},
            cone,
            linear_solver=scs.LinearSolver.QDLDL,
            max_iters=max_iters,
            eps_abs=tol,
            eps_rel=tol,
            eps_infeas=min(tol, 1e-6),
            normalize=False,
            verbose=True,
        )
        info = sol["info"]
        status = info["status"]
        z = sol.get("x")
        if z is not None and len(z) == red_sv + 1 and np.isfinite(z).all():
            x_sol = np.array(z[:red_sv], dtype=np.float64)
            t_sol = float(z[-1])
        else:
            x_sol, t_sol = None, float("nan")
        print(
            f"[SCS margin] status={status} time={time.time()-t0:.2f}s iters={info['iter']} pres={info['res_pri']:.3e} dres={info['res_dual']:.3e} gap={info['gap']:.3e} res_infeas={info['res_infeas']:.3e} t*={t_sol:+.6e}"
        )

    if x_sol is None:
        print("NO FINITE PRIMAL SOLUTION RETURNED.")
        return

    r_red = A_red_scs @ x_sol - c_norm
    x_plus, min_ev, n_neg, psd_dist = project_psd_svec_scs(x_sol, red_dims)
    r_red_psd = A_red_scs @ x_plus - c_norm
    print(f"  [Red x]     ||Ax-c||_2={np.linalg.norm(r_red):.3e} max_abs={np.max(np.abs(r_red))*c_scale:.3e} min_eig={min_ev:+.3e} n_neg={n_neg}")
    print(f"  [Red x_PSD] ||Ax+-c||_2={np.linalg.norm(r_red_psd):.3e} max_abs_psd={np.max(np.abs(r_red_psd))*c_scale:.3e} psd_dist={psd_dist:.3e}")

    # Lift strictly-PSD iterate back to original full SDP and independently verify
    x_lift = lift_reduced_x(x_plus, kept_info, dims, n_sv)
    r_lift = A_scs @ x_lift - c_norm
    print(f"  [Lift PSD]  ||A_orig x_lift - c||_2={np.linalg.norm(r_lift):.3e} max_abs_lift={np.max(np.abs(r_lift))*c_scale:.3e}")

    if save_lift:
        np.save(save_lift, x_lift)
        print(f"  [Lift PSD]  saved {save_lift}")

    # Check exact Weyl affine perturbation feasibility on A_red x = c if min_ev > 0
    if min_ev > 0.0:
        res_ls = spla.lsqr(A_red_scs, c_norm - A_red_scs @ x_sol, atol=1e-14, btol=1e-14, iter_lim=2000)
        dx = res_ls[0]
        dx_norm = float(np.linalg.norm(dx))
        x_exact = x_sol + dx
        r_ex = A_red_scs @ x_exact - c_norm
        x_ex_lift = lift_reduced_x(x_exact, kept_info, dims, n_sv)
        r_ex_lift = A_scs @ x_ex_lift - c_norm
        _, min_ev_ex, _, _ = project_psd_svec_scs(x_exact, red_dims)
        weyl_ok = (dx_norm < min_ev) and (min_ev_ex > 0.0)
        print(
            f"  [Weyl check] ||dx||_2={dx_norm:.3e} vs min_eig={min_ev:.3e} | min_eig(x+dx)={min_ev_ex:+.3e} | ||A_red(x+dx)-c||_2={np.linalg.norm(r_ex):.3e} | max_abs_orig={np.max(np.abs(r_ex_lift))*c_scale:.3e} | STRICT_WEYL_CERTIFIED={weyl_ok}"
        )


def reduce_sdp_by_coords(blocks, n_orb: int, x_vec: np.ndarray, dims: list[int], tau: float):
    """Coordinate-exact principal-submatrix facial reduction keeping diag(X_b) >= tau."""
    cache = {}
    kept_coords = []  # (b_idx, dim, keep_idx)
    red_dims = []
    rows_l, cols_scs_l, cols_cla_l, vals_l = [], [], [], []
    off_x = 0
    off_r = 0
    for b_idx, (dim, sidx, oids, vals) in enumerate(blocks):
        sv_d = dim * (dim + 1) // 2
        ds = np.array([x_vec[off_x + j * dim - j * (j - 1) // 2] for j in range(dim)], dtype=np.float64)
        off_x += sv_d
        keep_idx = np.where(ds >= tau)[0]
        r = int(len(keep_idx))
        if r == 0:
            continue
        kept_coords.append((b_idx, dim, keep_idx))
        red_dims.append(r)
        sv_r = r * (r + 1) // 2
        if len(vals) > 0:
            if r == dim:
                rows_l.append(oids)
                cols_scs_l.append(sidx.astype(np.int64) + off_r)
                j_arr, i_arr = np.triu_indices(r)
                mp = i_arr * (i_arr + 1) // 2 + j_arr
                cols_cla_l.append(mp[sidx].astype(np.int64) + off_r)
                vals_l.append(vals)
            else:
                old_to_new = np.full(dim, -1, dtype=np.int32)
                old_to_new[keep_idx] = np.arange(r, dtype=np.int32)
                i_d, j_d, _, _ = _svec_cache_for_dim(dim, cache)
                ni = old_to_new[i_d[sidx]].astype(np.int64)
                nj = old_to_new[j_d[sidx]].astype(np.int64)
                mask = (ni >= 0) & (nj >= 0)
                if np.any(mask):
                    ni_m = ni[mask]
                    nj_m = nj[mask]
                    new_sidx = nj_m * r - nj_m * (nj_m - 1) // 2 + (ni_m - nj_m)
                    new_cidx = ni_m * (ni_m + 1) // 2 + nj_m
                    rows_l.append(oids[mask])
                    cols_scs_l.append(new_sidx + off_r)
                    cols_cla_l.append(new_cidx + off_r)
                    vals_l.append(vals[mask])
        off_r += sv_r

    rows = np.concatenate(rows_l)
    cols_scs = np.concatenate(cols_scs_l)
    cols_cla = np.concatenate(cols_cla_l)
    vals = np.concatenate(vals_l)
    A_red_scs = sp.csc_matrix((vals, (rows, cols_scs)), shape=(n_orb, off_r))
    A_red_cla = sp.csc_matrix((vals, (rows, cols_cla)), shape=(n_orb, off_r))
    return kept_coords, red_dims, off_r, A_red_scs, A_red_cla


def lift_coord_x(x_red: np.ndarray, kept_coords, orig_dims: list[int], orig_n_sv: int) -> np.ndarray:
    cache = {}
    x_lift = np.zeros(orig_n_sv, dtype=np.float64)
    orig_offs = np.zeros(len(orig_dims), dtype=np.int64)
    cur = 0
    for b, d in enumerate(orig_dims):
        orig_offs[b] = cur
        cur += d * (d + 1) // 2
    off_r = 0
    for b_idx, dim, keep_idx in kept_coords:
        r = int(len(keep_idx))
        sv_r = r * (r + 1) // 2
        blk_r = x_red[off_r : off_r + sv_r]
        off_r += sv_r
        o_off = orig_offs[b_idx]
        if r == dim:
            x_lift[o_off : o_off + sv_r] = blk_r
        elif r == 1:
            oi = int(keep_idx[0])
            x_lift[o_off + oi * dim - oi * (oi - 1) // 2] = blk_r[0]
        else:
            ir, jr, _, _ = _svec_cache_for_dim(r, cache)
            oi = keep_idx[ir].astype(np.int64)
            oj = keep_idx[jr].astype(np.int64)
            o_sidx = oj * dim - oj * (oj - 1) // 2 + (oi - oj)
            x_lift[o_off + o_sidx] = blk_r
    return x_lift


def cmd_coord_reduce(sdp_path: str, x_npy: str | None, tau: float, solver_name: str, tol: float, max_iters: int, save_lift: str | None):
    t0 = time.time()
    m, n_orb, n_blks, c_scale, _, c_norm, _, dims, n_sv, A_scs, A_cla = load_sdp(sdp_path)
    _, _, _, _, _, _, _, blocks = load_sdp_per_block(sdp_path)
    if x_npy:
        x_init = np.load(x_npy)
    else:
        x_init, st = solve_clarabel_raw_m3(A_cla, c_norm, dims, n_orb, n_sv)
        print(f"Clarabel bootstrap: {st}")

    t_red = time.time()
    kept_coords, red_dims, red_sv, A_red_scs, A_red_cla = reduce_sdp_by_coords(blocks, n_orb, x_init, dims, tau)
    print(
        f"Coord facial reduction tau={tau:.0e}: blks {n_blks}->{len(red_dims)}, max_dim {max(dims)}->{max(red_dims)}, n_svec {n_sv}->{red_sv}, nnz {A_scs.nnz}->{A_red_scs.nnz} ({time.time()-t_red:.2f}s)"
    )

    x_sol = None
    y_eq = None
    if solver_name == "clarabel":
        import clarabel

        P = sp.csc_matrix((red_sv, red_sv), dtype=np.float64)
        q = np.zeros(red_sv, dtype=np.float64)
        A_full = sp.vstack([A_red_cla, -sp.eye(red_sv, format="csc")], format="csc")
        b_full = np.concatenate([c_norm, np.zeros(red_sv, dtype=np.float64)])
        cones = [clarabel.ZeroConeT(n_orb)] + [clarabel.PSDTriangleConeT(d) for d in red_dims]
        settings = clarabel.DefaultSettings()
        settings.verbose = True
        settings.tol_feas = tol
        settings.tol_gap_abs = tol
        settings.tol_gap_rel = tol
        sol = clarabel.DefaultSolver(P, q, A_full, b_full, cones, settings).solve()
        print(f"[Clarabel coord] status={sol.status} time={time.time()-t0:.2f}s iters={sol.iterations}")
        if sol.x is not None and len(sol.x) == red_sv and np.isfinite(sol.x).all() and np.any(sol.x):
            x_cla_r = np.array(sol.x, dtype=np.float64)
            x_sol = np.empty_like(x_cla_r)
            off = 0
            for d in red_dims:
                sv = d * (d + 1) // 2
                bc = x_cla_r[off : off + sv]
                if d == 1:
                    x_sol[off] = bc[0]
                else:
                    ja, ia = np.triu_indices(d)
                    x_sol[off : off + sv] = bc[ia * (ia + 1) // 2 + ja]
                off += sv
        if sol.z is not None and len(sol.z) >= n_orb:
            y_eq = np.array(sol.z[:n_orb], dtype=np.float64)
    else:
        import scs

        A_full = sp.vstack([A_red_scs, -sp.eye(red_sv, format="csc")], format="csc")
        b_full = np.concatenate([c_norm, np.zeros(red_sv, dtype=np.float64)])
        c_obj = np.zeros(red_sv, dtype=np.float64)
        sol = scs.solve(
            {"A": A_full, "b": b_full, "c": c_obj},
            {"z": n_orb, "s": red_dims},
            linear_solver=scs.LinearSolver.QDLDL,
            max_iters=max_iters,
            eps_abs=tol,
            eps_rel=tol,
            eps_infeas=min(tol, 1e-6),
            normalize=False,
            verbose=True,
        )
        info = sol["info"]
        print(
            f"[SCS coord] status={info['status']} time={time.time()-t0:.2f}s iters={info['iter']} pres={info['res_pri']:.3e} dres={info['res_dual']:.3e} gap={info['gap']:.3e} res_infeas={info['res_infeas']:.3e}"
        )
        x_raw = sol.get("x")
        if x_raw is not None and np.any(x_raw) and np.isfinite(x_raw).all():
            x_sol = np.array(x_raw, dtype=np.float64)
        y_raw = sol.get("y")
        if y_raw is not None and len(y_raw) >= n_orb and np.isfinite(y_raw[:n_orb]).all():
            y_eq = np.array(y_raw[:n_orb], dtype=np.float64)

    if x_sol is not None:
        r_red = A_red_scs @ x_sol - c_norm
        x_plus, min_ev, n_neg, psd_dist = project_psd_svec_scs(x_sol, red_dims)
        r_red_psd = A_red_scs @ x_plus - c_norm
        print(f"  [Red x]     ||Ax-c||_2={np.linalg.norm(r_red):.3e} max_abs={np.max(np.abs(r_red))*c_scale:.3e} min_eig={min_ev:+.3e} n_neg={n_neg}")
        print(f"  [Red x_PSD] ||Ax+-c||_2={np.linalg.norm(r_red_psd):.3e} max_abs_psd={np.max(np.abs(r_red_psd))*c_scale:.3e} psd_dist={psd_dist:.3e}")
        x_lift = lift_coord_x(x_plus, kept_coords, dims, n_sv)
        r_lift = A_scs @ x_lift - c_norm
        print(f"  [Lift PSD]  ||A_orig x_lift - c||_2={np.linalg.norm(r_lift):.3e} max_abs_lift={np.max(np.abs(r_lift))*c_scale:.3e}")
        if save_lift:
            np.save(save_lift, x_lift)
            print(f"  [Lift PSD]  saved {save_lift}")

    if y_eq is not None:
        yn = float(np.linalg.norm(y_eq))
        if yn > 0.0:
            yh = y_eq / yn
            yc = float(np.dot(yh, c_norm))
            Aty = A_red_scs.T @ yh
            me_p = min_eig_svec_scs(Aty, red_dims)
            me_m = min_eig_svec_scs(-Aty, red_dims)
            print(f"  [Dual y_eq] ||y_eq||={yn:.3e} <y_hat,c>={yc:+.6e} min_eig(A_red*(y_hat))={me_p:+.6e} min_eig(A_red*(-y_hat))={me_m:+.6e}")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_aud = sub.add_parser("audit")
    p_aud.add_argument("sdp")
    p_aud.add_argument("--x-npy", default=None)
    p_aud.add_argument("--taus", nargs="+", type=float, default=[1e-7, 1e-6, 1e-5, 1e-4])

    p_cer = sub.add_parser("certify-margin")
    p_cer.add_argument("sdp")
    p_cer.add_argument("--x-npy", default=None)
    p_cer.add_argument("--tau", type=float, default=None)
    p_cer.add_argument("--solver", choices=["clarabel", "scs"], default="scs")
    p_cer.add_argument("--tol", type=float, default=1e-8)
    p_cer.add_argument("--max-iters", type=int, default=3000)
    p_cer.add_argument("--save-lift", default=None)

    p_crd = sub.add_parser("coord-reduce")
    p_crd.add_argument("sdp")
    p_crd.add_argument("--x-npy", default=None)
    p_crd.add_argument("--tau", type=float, default=1e-8)
    p_crd.add_argument("--solver", choices=["clarabel", "scs"], default="scs")
    p_crd.add_argument("--tol", type=float, default=1e-9)
    p_crd.add_argument("--max-iters", type=int, default=10000)
    p_crd.add_argument("--save-lift", default=None)

    args = ap.parse_args()
    if args.cmd == "audit":
        cmd_audit(args.sdp, args.x_npy, args.taus)
    elif args.cmd == "certify-margin":
        cmd_certify_margin(args.sdp, args.x_npy, args.tau, args.solver, args.tol, args.max_iters, args.save_lift)
    else:
        cmd_coord_reduce(args.sdp, args.x_npy, args.tau, args.solver, args.tol, args.max_iters, args.save_lift)


if __name__ == "__main__":
    main()
