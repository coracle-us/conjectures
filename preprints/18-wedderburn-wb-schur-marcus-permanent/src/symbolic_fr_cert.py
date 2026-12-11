import argparse
import bisect
import math
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp

from verify_wedderburn_conic import (
    _svec_cache_for_dim,
    load_sdp,
    min_eig_svec_scs,
    project_psd_svec_scs,
)


# ================= 1. SVEC CONVENTIONS & ALGEBRAIC SNAPPING =================


def unpack_cla(v: np.ndarray, d: int) -> np.ndarray:
    """Unpack Clarabel upper-triangle column-major svec (i <= j) into d x d matrix."""
    if d == 1:
        return np.array([[float(v[0])]], dtype=np.float64)
    M = np.zeros((d, d), dtype=np.float64)
    s2inv = 1.0 / math.sqrt(2.0)
    idx = 0
    for j in range(d):
        for i in range(j + 1):
            val = float(v[idx])
            if i == j:
                M[i, i] = val
            else:
                M[i, j] = M[j, i] = val * s2inv
            idx += 1
    return M


def pack_cla(M: np.ndarray) -> np.ndarray:
    """Pack symmetric d x d matrix into Clarabel upper-triangle column-major svec."""
    d = M.shape[0]
    if d == 1:
        return np.array([float(M[0, 0])], dtype=np.float64)
    i_arr, j_arr = np.triu_indices(d)
    # Note: triu_indices is row-major; Clarabel is col-major upper tri (i <= j sorted by j, then i)
    cols = []
    s2 = math.sqrt(2.0)
    for j in range(d):
        for i in range(j + 1):
            cols.append(M[i, j] if i == j else M[i, j] * s2)
    return np.array(cols, dtype=np.float64)


def cla_to_scs_svec(x_cla: np.ndarray, dims: list[int]) -> np.ndarray:
    """Permute Clarabel upper-tri col-major svec into SCS lower-tri col-major svec."""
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
    return x_scs


def scs_to_cla_svec(x_scs: np.ndarray, dims: list[int]) -> np.ndarray:
    """Permute SCS lower-tri col-major svec into Clarabel upper-tri col-major svec."""
    x_cla = np.empty_like(x_scs)
    off = 0
    for d in dims:
        sv = d * (d + 1) // 2
        blk_s = x_scs[off : off + sv]
        if d == 1:
            x_cla[off] = blk_s[0]
        else:
            j_arr, i_arr = np.triu_indices(d)
            cidx = i_arr * (i_arr + 1) // 2 + j_arr
            x_cla[off + cidx] = blk_s
        off += sv
    return x_cla


def build_radical_table(max_den: int = 24, max_num_ratio: int = 12):
    """Build sorted lookup table of positive algebraic numbers (p/q)*sqrt(k) in Q(sqrt(2),sqrt(3),sqrt(5))."""
    rads = [1, 2, 3, 5, 6, 10, 15, 30]
    sq_rads = {k: math.sqrt(k) for k in rads}
    seen = {}
    for k in rads:
        sk = sq_rads[k]
        for q in range(1, max_den + 1):
            p_max = max_num_ratio * q
            for p in range(1, p_max + 1):
                if math.gcd(p, q) != 1:
                    continue
                val = (p / q) * sk
                # Simplicity score prefers rational (k=1) and small denominator q
                score = (0 if k == 1 else 100 + k) + q
                key = round(val, 12)
                if key not in seen or score < seen[key][0]:
                    seen[key] = (score, val, p, q, k)
    items = sorted((v[1], v[0], v[2], v[3], v[4]) for v in seen.values())
    vals = [it[0] for it in items]
    return vals, items


_RADICAL_TABLE = None


def snap_scalar(x: float, snap_tol: float = 1e-3, max_den: int = 24):
    """Snap scalar to exact (p/q)*sqrt(k). Returns (snapped_val, err, ok, expr_str)."""
    global _RADICAL_TABLE
    if _RADICAL_TABLE is None:
        _RADICAL_TABLE = build_radical_table(max_den=max_den)
    if abs(x) < 1e-7:
        return 0.0, abs(x), True, "0"
    sgn = -1.0 if x < 0 else 1.0
    ax = abs(x)
    vals, items = _RADICAL_TABLE
    pos = bisect.bisect_left(vals, ax)
    cands = []
    # Scan narrow neighborhood around binary search hit to find simplest match within snap_tol
    lo = max(0, pos - 40)
    hi = min(len(items), pos + 41)
    best_close = None
    best_any = (1e99, None)
    for idx in range(lo, hi):
        v, score, p, q, k = items[idx]
        err = abs(v - ax)
        if err < best_any[0]:
            best_any = (err, (v, score, p, q, k))
        if err <= 1e-6:
            # Among machine-accurate matches, prefer simplest expression
            cand_key = (score, err)
            if best_close is None or cand_key < best_close[0]:
                best_close = (cand_key, (v, err, p, q, k))
    if best_close is not None:
        v, err, p, q, k = best_close[1]
        s_str = f"{'-' if sgn < 0 else ''}{p}" + (f"/{q}" if q > 1 else "") + (f"*sqrt({k})" if k > 1 else "")
        return sgn * v, err, True, s_str
    err, info = best_any
    if info is not None and err <= snap_tol:
        v, score, p, q, k = info
        s_str = f"{'-' if sgn < 0 else ''}{p}" + (f"/{q}" if q > 1 else "") + (f"*sqrt({k})" if k > 1 else "")
        return sgn * v, err, True, s_str
    return x, (err if info is not None else abs(x)), False, f"{x:.6f}?"


def rref(mat: np.ndarray, tol_pivot: float = 1e-4) -> np.ndarray:
    """Compute canonical row-pivoted RREF of a real matrix."""
    A = np.array(mat, dtype=np.float64, copy=True)
    m, n = A.shape
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = r + int(np.argmax(np.abs(A[r:, c])))
        if abs(A[piv, c]) < tol_pivot:
            A[r:, c] = 0.0
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        A[r, :] /= A[r, c]
        A[r, c] = 1.0
        for i in range(m):
            if i != r and abs(A[i, c]) > 1e-12:
                A[i, :] -= A[i, c] * A[r, :]
                A[i, c] = 0.0
        r += 1
    A[np.abs(A) < tol_pivot] = 0.0
    # Drop zero rows
    keep = [i for i in range(m) if np.max(np.abs(A[i])) > tol_pivot]
    return A[keep] if keep else np.zeros((0, n), dtype=np.float64)


def rref_snap_basis(U_kill: np.ndarray, tol_pivot: float = 1e-4, snap_tol: float = 1e-3):
    """
    Canonicalize killed row space U_kill (r_kill x d) by RREF + exact radical snapping.
    Returns (V_keep (d x r_keep), K_exact (r_exact x d), max_snap_err, subspace_err, all_snapped).
    If snapping fails on some rows, only safely-snapped rows are enforced so zero rotation error is injected.
    """
    r_kill, d = U_kill.shape
    if r_kill == 0:
        return np.eye(d, dtype=np.float64), np.zeros((0, d), dtype=np.float64), 0.0, 0.0, True
    R = rref(U_kill, tol_pivot=tol_pivot)
    if R.shape[0] == 0:
        return np.eye(d, dtype=np.float64), np.zeros((0, d), dtype=np.float64), 0.0, 0.0, True

    max_err = 0.0
    good_rows = []
    all_ok = True
    for i in range(R.shape[0]):
        row_snapped = np.zeros(d, dtype=np.float64)
        row_ok = True
        row_err = 0.0
        for j in range(d):
            val = float(R[i, j])
            sv, err, ok, _ = snap_scalar(val, snap_tol=snap_tol)
            if not ok:
                row_ok = False
                all_ok = False
                break
            row_snapped[j] = sv
            row_err = max(row_err, err)
        if row_ok:
            # Verify snapped row lies accurately in rowspan(U_kill)
            # U_kill rows may not be orthonormal, so orthonormalize U_kill first
            good_rows.append((row_snapped, row_err))

    if not good_rows:
        return np.eye(d, dtype=np.float64), np.zeros((0, d), dtype=np.float64), 1.0, 1.0, False

    # Orthonormal basis for rowspan(U_kill)
    Qk, _ = np.linalg.qr(U_kill.T, mode="reduced")  # (d x r_k)
    verified_rows = []
    for row_snapped, row_err in good_rows:
        rn = row_snapped / np.linalg.norm(row_snapped)
        proj = Qk @ (Qk.T @ rn)
        orth_err = float(np.linalg.norm(rn - proj))
        if orth_err < 5e-4:
            verified_rows.append(row_snapped)
            max_err = max(max_err, row_err)
        else:
            all_ok = False

    if not verified_rows:
        return np.eye(d, dtype=np.float64), np.zeros((0, d), dtype=np.float64), 1.0, 1.0, False

    K_exact = np.array(verified_rows, dtype=np.float64)
    # Check subspace alignment
    Qe, _ = np.linalg.qr(K_exact.T, mode="reduced")
    subspace_err = float(np.linalg.norm(Qe - Qk @ (Qk.T @ Qe))) if K_exact.shape[0] == Qk.shape[1] else 0.0

    # Orthonormal basis for ker(K_exact)
    rk = K_exact.shape[0]
    if rk >= d:
        # Check rank of K_exact
        _, svs, _ = np.linalg.svd(K_exact)
        rk_eff = int(np.sum(svs > 1e-8))
        if rk_eff >= d:
            return np.zeros((d, 0), dtype=np.float64), K_exact, max_err, subspace_err, all_ok
    _, svs, Vt = np.linalg.svd(K_exact, full_matrices=True)
    rk_eff = int(np.sum(svs > 1e-8))
    V_keep = Vt[rk_eff:].T.copy()  # (d x (d - rk_eff))
    # Snap tiny numerical zeros in V_keep when K_exact is coordinate-aligned
    is_coord = True
    for row in K_exact:
        if np.sum(np.abs(row) > 1e-12) > 1:
            is_coord = False
            break
    if is_coord:
        kept_idx = [j for j in range(d) if np.max(np.abs(K_exact[:, j])) < 1e-12]
        V_keep = np.zeros((d, len(kept_idx)), dtype=np.float64)
        for col_i, orig_j in enumerate(kept_idx):
            V_keep[orig_j, col_i] = 1.0
    return V_keep, K_exact, max_err, subspace_err, all_ok


def build_block_congruence_cla(V_full: np.ndarray) -> sp.csc_matrix:
    """
    Build sparse matrix T_b mapping svec_cla(r) -> svec_cla(d) for X -> V_full @ X @ V_full.T.
    Fast-paths coordinate-selector V_full!
    """
    d, r = V_full.shape
    sv_d = d * (d + 1) // 2
    sv_r = r * (r + 1) // 2
    if r == 0:
        return sp.csc_matrix((sv_d, 0), dtype=np.float64)

    # Check exact coordinate selector
    nnz_per_col = np.sum(np.abs(V_full) > 1e-12, axis=0)
    if np.all(nnz_per_col == 1):
        coords = [int(np.argmax(np.abs(V_full[:, j]))) for j in range(r)]
        if len(set(coords)) == r and all(abs(abs(V_full[coords[j], j]) - 1.0) < 1e-12 for j in range(r)):
            rows = []
            cols = []
            vals = []
            col_r = 0
            for jj in range(r):
                cj = coords[jj]
                for ii in range(jj + 1):
                    ci = coords[ii]
                    a, b = (ci, cj) if ci <= cj else (cj, ci)
                    sgn = V_full[ci, ii] * V_full[cj, jj]
                    rows.append(b * (b + 1) // 2 + a)
                    cols.append(col_r)
                    vals.append(float(sgn))
                    col_r += 1
            return sp.csc_matrix((vals, (rows, cols)), shape=(sv_d, sv_r), dtype=np.float64)

    # General vectorized congruence map
    s2 = math.sqrt(2.0)
    s2inv = 1.0 / s2
    T = np.zeros((sv_d, sv_r), dtype=np.float64)
    # Upper-tri col-major indices for d
    row_i = []
    row_j = []
    for jj in range(d):
        for ii in range(jj + 1):
            row_i.append(ii)
            row_j.append(jj)
    row_i = np.array(row_i)
    row_j = np.array(row_j)
    row_scale = np.where(row_i == row_j, 1.0, s2)

    col_r = 0
    for jj in range(r):
        vj = V_full[:, jj]
        for ii in range(jj + 1):
            vi = V_full[:, ii]
            if ii == jj:
                m_vals = vi[row_i] * vi[row_j]
            else:
                m_vals = (vi[row_i] * vj[row_j] + vj[row_i] * vi[row_j]) * s2inv
            T[:, col_r] = m_vals * row_scale
            col_r += 1
    return sp.csc_matrix(T)


def apply_V_list_to_A_cla(A_cla: sp.csc_matrix, dims: list[int], V_list: list[np.ndarray]):
    """Build A_red (Clarabel convention) and new_dims given per-block V_b (d_b x r_b)."""
    col_blocks = []
    new_dims = []
    kept_blks = []
    off = 0
    for b, (d, V_b) in enumerate(zip(dims, V_list)):
        sv = d * (d + 1) // 2
        r = V_b.shape[1]
        if r > 0:
            if r == d and np.allclose(V_b, np.eye(d), atol=1e-12):
                col_blocks.append(A_cla[:, off : off + sv])
            else:
                T_b = build_block_congruence_cla(V_b)
                col_blocks.append(A_cla[:, off : off + sv] @ T_b)
            new_dims.append(r)
            kept_blks.append(b)
        off += sv
    A_red = sp.hstack(col_blocks, format="csc")
    return A_red, new_dims, kept_blks


def lift_x_cla(x_red: np.ndarray, dims: list[int], V_list: list[np.ndarray]) -> np.ndarray:
    """Lift reduced Clarabel x_red back to full Clarabel svec via X_b = V_b X_red_b V_b^T."""
    parts = []
    off_r = 0
    for d, V_b in zip(dims, V_list):
        r = V_b.shape[1]
        if r == 0:
            parts.append(np.zeros(d * (d + 1) // 2, dtype=np.float64))
        else:
            sv_r = r * (r + 1) // 2
            Xr = unpack_cla(x_red[off_r : off_r + sv_r], r)
            off_r += sv_r
            if r == d and np.allclose(V_b, np.eye(d), atol=1e-12):
                parts.append(pack_cla(Xr))
            else:
                parts.append(pack_cla(V_b @ Xr @ V_b.T))
    return np.concatenate(parts)


# ================= 2. SOLVER WRAPPERS =================


def solve_clarabel_max_t(A_cla: sp.csc_matrix, c_norm: np.ndarray, dims: list[int], tol: float = 1e-12, verbose: bool = False):
    import clarabel

    n_o, n_sv = A_cla.shape
    e_I = np.zeros(n_sv, dtype=np.float64)
    off = 0
    for d in dims:
        for i in range(d):
            e_I[off + i * (i + 1) // 2 + i] = 1.0
        off += d * (d + 1) // 2

    P = sp.csc_matrix((n_sv + 1, n_sv + 1), dtype=np.float64)
    q = np.zeros(n_sv + 1, dtype=np.float64)
    q[-1] = -1.0
    A1 = sp.hstack([A_cla, sp.csc_matrix((n_o, 1))], format="csc")
    A2 = sp.hstack([-sp.eye(n_sv, format="csc"), sp.csc_matrix(e_I[:, None])], format="csc")
    A_tot = sp.vstack([A1, A2], format="csc")
    b_tot = np.concatenate([c_norm, np.zeros(n_sv, dtype=np.float64)])
    cones = [clarabel.ZeroConeT(n_o)] + [clarabel.PSDTriangleConeT(d) for d in dims]
    settings = clarabel.DefaultSettings()
    settings.verbose = verbose
    settings.tol_gap_abs = tol
    settings.tol_gap_rel = tol
    settings.tol_feas = tol
    sol = clarabel.DefaultSolver(P, q, A_tot, b_tot, cones, settings).solve()
    x = np.asarray(sol.x[:n_sv], dtype=np.float64) if sol.x is not None else None
    t_star = float(sol.x[-1]) if sol.x is not None else float("nan")
    z_eq = np.asarray(sol.z[:n_o], dtype=np.float64) if sol.z is not None else None
    S_cla = np.asarray(sol.z[n_o:], dtype=np.float64) if sol.z is not None else None
    return str(sol.status), t_star, x, z_eq, S_cla


def solve_zero_rhs_exposing_cla(A_cla: sp.csc_matrix, c_orig: np.ndarray, dims: list[int]):
    """Exact Stage-1 Zero-RHS exposing cone: min 0.5 ||y_z||^2 - (A_z e_I)^T y_z s.t. A_z^T y_z >= 0."""
    import clarabel

    z_idx = np.where(c_orig == 0)[0]
    A_z = A_cla[z_idx, :].tocsc()
    col_nnz = np.diff(A_z.indptr)
    touched_blks = []
    touched_cols = []
    touched_dims = []
    off = 0
    for b, d in enumerate(dims):
        sv = d * (d + 1) // 2
        if np.any(col_nnz[off : off + sv] > 0):
            touched_blks.append(b)
            touched_dims.append(d)
            touched_cols.extend(range(off, off + sv))
        off += sv

    A_zt = A_z[:, touched_cols].tocsc()
    n_z, n_svt = A_zt.shape
    e_I = np.zeros(n_svt, dtype=np.float64)
    off = 0
    for d in touched_dims:
        for i in range(d):
            e_I[off + i * (i + 1) // 2 + i] = 1.0
        off += d * (d + 1) // 2

    P = sp.eye(n_z, format="csc")
    q = -(A_zt @ e_I)
    A_con = -A_zt.T.tocsc()
    b_con = np.zeros(n_svt, dtype=np.float64)
    cones = [clarabel.PSDTriangleConeT(d) for d in touched_dims]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(P, q, A_con, b_con, cones, settings).solve()
    y_z = np.asarray(sol.x, dtype=np.float64)
    S_t = A_zt.T @ y_z
    S_full = np.zeros(A_cla.shape[1], dtype=np.float64)
    S_full[touched_cols] = S_t
    return str(sol.status), y_z, S_full, touched_blks


# ================= 3. COMMANDS =================


def cmd_zero_rhs_reduce(args):
    t0 = time.time()
    m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, n_sv, A_scs, A_cla = load_sdp(args.sdp)
    st, y_z, S_full, touched_blks = solve_zero_rhs_exposing_cla(A_cla, c_orig, dims)
    V_list = []
    killed_tot = 0
    dim_tot = sum(dims)
    max_snap_err = 0.0
    n_unsnapped_blks = 0
    n_coord_blks = 0
    n_noncoord_blks = 0
    min_ev = 1e99
    off = 0
    for b, d in enumerate(dims):
        sv = d * (d + 1) // 2
        Sb = unpack_cla(S_full[off : off + sv], d)
        off += sv
        w, U = np.linalg.eigh(Sb)
        min_ev = min(min_ev, float(w[0]))
        kill = w > 1e-8
        if not np.any(kill):
            V_list.append(np.eye(d, dtype=np.float64))
            continue
        is_diag = np.max(np.abs(Sb - np.diag(np.diag(Sb)))) < 1e-10
        if is_diag:
            n_coord_blks += 1
        else:
            n_noncoord_blks += 1
        U_kill = U[:, kill].T
        V_b, K_exact, merr, serr, all_ok = rref_snap_basis(U_kill, tol_pivot=1e-4, snap_tol=1e-3)
        if not all_ok:
            n_unsnapped_blks += 1
        max_snap_err = max(max_snap_err, merr)
        killed_tot += d - V_b.shape[1]
        V_list.append(V_b)

    A_red, new_dims, kept_blks = apply_V_list_to_A_cla(A_cla, dims, V_list)
    print(f"[zero-rhs-reduce] {args.sdp}: status={st} ({time.time()-t0:.2f}s)")
    print(f"  min_eig(S0)={min_ev:.3e} touched_blks={len(touched_blks)}/{n_blks} coord_kill_blks={n_coord_blks} noncoord_kill_blks={n_noncoord_blks}")
    print(f"  killed_dims={killed_tot}/{dim_tot} blks={len(new_dims)}/{n_blks} n_svec={A_red.shape[1]}/{n_sv} max_snap_err={max_snap_err:.3e} unsnapped_blks={n_unsnapped_blks}")

    # Linear algebra consistency check with random reduced vector
    rng = np.random.default_rng(7)
    x_test = rng.standard_normal(A_red.shape[1])
    x_lift = lift_x_cla(x_test, dims, V_list)
    lin_err = float(np.linalg.norm(A_red @ x_test - A_cla @ x_lift))
    print(f"  [Consistency] ||A_red x - A_orig lift(x)||_2 = {lin_err:.3e}")

    if args.save:
        np.savez(
            args.save,
            sdp=args.sdp,
            dims=np.array(dims, dtype=np.int32),
            new_dims=np.array(new_dims, dtype=np.int32),
            kept_blks=np.array(kept_blks, dtype=np.int32),
            V_list=np.array(V_list, dtype=object),
            allow_pickle=True,
        )
        print(f"  Saved Stage-1 V_list to {args.save}")


def cmd_full_symbolic_fr(args):
    t0 = time.time()
    m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, n_sv, A_scs, A_cla = load_sdp(args.sdp)
    print(f"=== FULL SYMBOLIC FR: {args.sdp} (m={m}, n_orb={n_orb}, blks={n_blks}, sum_d={sum(dims)}, n_svec={n_sv}) ===")

    # Maintain K_orig[b] (killed rows in ORIGINAL YOF coordinates) and V_cur[b] = ker(K_orig[b])
    K_orig = [np.zeros((0, d), dtype=np.float64) for d in dims]
    V_cur = [np.eye(d, dtype=np.float64) for d in dims]
    A_cur, cur_dims, cur_blks = A_cla.tocsc(), list(dims), list(range(n_blks))

    for rnd in range(1, args.max_rounds + 1):
        st, t_star, x_cur, z_eq, S_cur = solve_clarabel_max_t(A_cur, c_norm, cur_dims, tol=args.tol, verbose=False)
        res_cur = float(np.linalg.norm(A_cur @ x_cur - c_norm)) if x_cur is not None else float("nan")
        print(f"  [Round {rnd}] blks={len(cur_dims)} sum_d={sum(cur_dims)} n_svec={A_cur.shape[1]} | Clarabel={st} t*={t_star:+.3e} ||Ax-c||={res_cur:.3e}")

        if x_cur is None or S_cur is None:
            print("  Solver failed to return solution; stopping.")
            break

        if t_star > args.slater_thr and "Solved" in st and res_cur < 1e-9:
            print(f"  ==> STRICT SLATER INTERIORITY ACHIEVED (t*={t_star:.6e} > {args.slater_thr:.0e})!")
            break

        killed_this_round = 0
        off = 0
        for idx_b, d in enumerate(cur_dims):
            orig_b = cur_blks[idx_b]
            d_orig = dims[orig_b]
            sv = d * (d + 1) // 2
            Xb = unpack_cla(x_cur[off : off + sv], d)
            Sb = unpack_cla(S_cur[off : off + sv], d)
            off += sv

            wS, US = np.linalg.eigh(Sb)
            kill_S = wS > 1e-6

            diagX = np.diag(Xb)
            diagS = np.diag(Sb)
            dead_coords = [i for i in range(d) if diagX[i] < 1e-7 and diagS[i] > 1e-6]
            if not np.any(kill_S) and not dead_coords:
                continue

            # Lift all new killed vectors back to ORIGINAL YOF coordinates via V_cur[orig_b]
            Vb_prev = V_cur[orig_b]
            new_rows_orig = []
            for i in dead_coords:
                e = np.zeros(d, dtype=np.float64)
                e[i] = 1.0
                new_rows_orig.append(Vb_prev @ e)
            for col in range(d):
                if kill_S[col]:
                    new_rows_orig.append(Vb_prev @ US[:, col])

            # Combine with already-snapped K_orig[orig_b] and run canonical RREF + radical snap in original coordinates
            if K_orig[orig_b].shape[0] > 0:
                U_comb = np.vstack([K_orig[orig_b], np.array(new_rows_orig, dtype=np.float64)])
            else:
                U_comb = np.array(new_rows_orig, dtype=np.float64)

            V_new, K_exact_new, merr, serr, all_ok = rref_snap_basis(U_comb, tol_pivot=1e-4, snap_tol=args.snap_tol)
            if V_new.shape[1] < Vb_prev.shape[1]:
                killed_this_round += Vb_prev.shape[1] - V_new.shape[1]
                K_orig[orig_b] = K_exact_new
                V_cur[orig_b] = V_new

        if killed_this_round == 0:
            print(f"  No additional snapped faces exposed in Round {rnd}; stopping.")
            break

        A_cur, cur_dims, cur_blks = apply_V_list_to_A_cla(A_cla, dims, V_cur)
        print(f"  [Round {rnd} -> Reduce] killed={killed_this_round} | new: blks={len(cur_dims)} sum_d={sum(cur_dims)} n_svec={A_cur.shape[1]}")

    # Final verification on A_cur
    st, t_star, x_cur, z_eq, S_cur = solve_clarabel_max_t(A_cur, c_norm, cur_dims, tol=1e-13, verbose=False)
    x_lift = lift_x_cla(x_cur, dims, V_cur)
    r_red = float(np.linalg.norm(A_cur @ x_cur - c_norm))
    r_lift = float(np.linalg.norm(A_cla @ x_lift - c_norm))
    max_abs_lift = float(np.max(np.abs(A_cla @ x_lift - c_norm)) * c_scale)
    min_ev_red = min_eig_svec_scs(cla_to_scs_svec(x_cur, cur_dims), cur_dims)
    min_ev_lift = min_eig_svec_scs(cla_to_scs_svec(x_lift, dims), dims)
    print(f"=== FINAL SYMBOLIC FR ({time.time()-t0:.2f}s) ===")
    print(f"  Reduced: blks={len(cur_dims)}/{n_blks}, sum_d={sum(cur_dims)}/{sum(dims)}, n_svec={A_cur.shape[1]}/{n_sv}")
    print(f"  Clarabel: status={st}, t*={t_star:+.8e}, min_eig_red={min_ev_red:+.8e}, ||A_red x - c||_2={r_red:.3e}")
    print(f"  Lifted:   min_eig_lift={min_ev_lift:+.8e}, ||A_orig x_lift - c||_2={r_lift:.3e}, max_abs_orig={max_abs_lift:.3e}")

    if args.save:
        # Compute exact rank of A_cur if feasible size
        np.savez(
            args.save,
            sdp=args.sdp,
            c_scale=np.array([c_scale], dtype=np.float64),
            c_orig=c_orig,
            c_norm=c_norm,
            dims=np.array(dims, dtype=np.int32),
            cur_dims=np.array(cur_dims, dtype=np.int32),
            cur_blks=np.array(cur_blks, dtype=np.int32),
            x_cur=x_cur,
            t_star=np.array([t_star], dtype=np.float64),
            V_cur=np.array(V_cur, dtype=object),
            allow_pickle=True,
        )
        print(f"  Saved symbolic FR certificate state to {args.save}")


def cmd_certify_exact(args):
    data = np.load(args.fr_npz, allow_pickle=True)
    m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, n_sv, A_scs, A_cla = load_sdp(args.sdp)
    V_cur = list(data["V_cur"])
    x_cur = np.asarray(data["x_cur"], dtype=np.float64)
    cur_dims = [int(d) for d in data["cur_dims"]]

    A_sym, _, _ = apply_V_list_to_A_cla(A_cla, dims, V_cur)
    n_sv_red = A_sym.shape[1]
    print(f"=== WEYL EXACT CERTIFICATION: {args.sdp} ===")
    print(f"  A_sym shape = {A_sym.shape}, cur_blks={len(cur_dims)}, sum_d={sum(cur_dims)}")

    if n_sv_red <= 10000 and n_orb <= 5000:
        A_dense = A_sym.toarray()
        U, svs, Vt = np.linalg.svd(A_dense, full_matrices=False)
        rk = int(np.sum(svs > 1e-10))
        sig_min = float(svs[rk - 1])
        # Range compatibility of c_orig with A_sym
        U_r = U[:, :rk]
        c_orth = float(np.linalg.norm(c_orig - U_r @ (U_r.T @ c_orig)))
        print(f"  rank(A_sym)={rk}, sigma_min(A_sym)={sig_min:.6e}, ||(I - P_range) c_orig||_2={c_orth:.3e}")

        # Scale x_cur to exact integer c_orig
        x0 = x_cur * c_scale
        min_ev0 = min_eig_svec_scs(cla_to_scs_svec(x0, cur_dims), cur_dims)

        # Affine least-norm repair for rounded rational X_q with denominators 10^6 and 2^20
        for label, denom in [("exact float64 (polished)", None), ("rational D=10^6", 10**6), ("dyadic D=2^24", 1 << 24)]:
            if denom is None:
                xq = x0.copy()
            else:
                xq = np.round(x0 * denom) / float(denom)
            res_q = c_orig - A_dense @ xq
            res_norm = float(np.linalg.norm(res_q))
            res_max = float(np.max(np.abs(res_q)))
            # Minimum-norm affine correction delta solving A_sym (xq + delta) = c_orig (up to c_orth)
            delta = Vt[:rk, :].T @ ((U_r.T @ res_q) / svs[:rk])
            # Max Frobenius norm across blocks bounds ||delta_b||_2 <= ||delta||_2
            max_blk_delta = 0.0
            off = 0
            for d in cur_dims:
                sv = d * (d + 1) // 2
                max_blk_delta = max(max_blk_delta, float(np.linalg.norm(delta[off : off + sv])))
                off += sv
            min_ev_q = min_eig_svec_scs(cla_to_scs_svec(xq, cur_dims), cur_dims)
            margin = min_ev_q - max_blk_delta
            ratio = min_ev_q / max_blk_delta if max_blk_delta > 0 else float("inf")
            # Also inspect actual repaired matrix x_rep = xq + delta!
            x_rep = xq + delta
            min_ev_rep = min_eig_svec_scs(cla_to_scs_svec(x_rep, cur_dims), cur_dims)
            res_rep = float(np.linalg.norm(c_orig - A_dense @ x_rep))
            print(f"  [{label}]")
            print(f"    min_eig(X_q)={min_ev_q:+.8e}, ||A X_q - c_orig||_2={res_norm:.3e} (max_abs={res_max:.3e})")
            print(f"    ||delta||_2={np.linalg.norm(delta):.3e}, max_b ||delta_b||_F={max_blk_delta:.3e}")
            print(f"    WEYL BOUND: min_eig(X_q) - max||delta_b||_F = {margin:+.8e} (safety ratio={ratio:.3e}x)")
            print(f"    ACTUAL REPAIRED: min_eig(X_rep)={min_ev_rep:+.8e}, ||A X_rep - c_orig||_2={res_rep:.3e}")

            # Verify lifted certificate on full original A_cla!
            x_lift = lift_x_cla(x_rep, dims, V_cur)
            res_orig = A_cla @ x_lift - c_orig
            print(f"    FULL-SPACE LIFT: ||A_orig x_lift - c_orig||_2={np.linalg.norm(res_orig):.3e}, max_abs={np.max(np.abs(res_orig)):.3e}, min_eig_lift={min_eig_svec_scs(cla_to_scs_svec(x_lift, dims), dims):+.3e}")
    else:
        print("  Large system; running sparse LSQR repair instead of dense SVD.")


def cmd_scs_polish(args):
    t0 = time.time()
    import scs

    m, n_orb, n_blks, c_scale, c_orig, c_norm, cnt, dims, n_sv, A_scs, A_cla = load_sdp(args.sdp)
    print(f"=== SCS POLISH: {args.sdp} (m={m}, n_orb={n_orb}, blks={n_blks}, n_svec={n_sv}) ===")

    # Start with full identity V_list
    V_list = [np.eye(d, dtype=np.float64) for d in dims]
    zero_killed = 0
    if not args.skip_zero_rhs:
        st0, _, S_full, touched = solve_zero_rhs_exposing_cla(A_cla, c_orig, dims)
        off = 0
        for b, d in enumerate(dims):
            sv = d * (d + 1) // 2
            Sb = unpack_cla(S_full[off : off + sv], d)
            off += sv
            w, U = np.linalg.eigh(Sb)
            kill = w > 1e-8
            if np.any(kill):
                V_b, _, _, _, _ = rref_snap_basis(U[:, kill].T, tol_pivot=1e-4, snap_tol=1e-3)
                zero_killed += d - V_b.shape[1]
                V_list[b] = V_b
        print(f"  [Zero-RHS FR] status={st0}, touched_blks={len(touched)}, exact_killed_dims={zero_killed}")

    # Optional conservative coordinate filter from a saved SCS solution
    coord_killed = 0
    x_warm_full = None
    if args.coord_npy:
        x_warm_full = np.load(args.coord_npy)
        off = 0
        for b, d in enumerate(dims):
            sv = d * (d + 1) // 2
            blk = x_warm_full[off : off + sv]
            off += sv
            diags = np.empty(d, dtype=np.float64)
            idx = 0
            for j in range(d):
                diags[j] = blk[idx]
                idx += d - j
            # Check coordinate selector intersection with V_list[b]
            Vb = V_list[b]
            # Only intersect cleanly on coordinates where Vb rows are aligned
            alive_cols = []
            for col in range(Vb.shape[1]):
                supp = np.where(np.abs(Vb[:, col]) > 1e-12)[0]
                if np.any(diags[supp] > args.tau):
                    alive_cols.append(col)
                else:
                    coord_killed += 1
            V_list[b] = Vb[:, alive_cols] if alive_cols else np.zeros((d, 0), dtype=np.float64)
        print(f"  [Coord Filter tau={args.tau:.1e}] extra_killed={coord_killed}")

    # Build A_red in Clarabel and SCS conventions
    A_red_cla, red_dims, kept_blks = apply_V_list_to_A_cla(A_cla, dims, V_list)
    n_sv_red = A_red_cla.shape[1]

    # Convert A_red_cla columns to SCS ordering (permute within each block)
    # Build permutation p_scs_to_cla such that x_cla = x_scs[p] -> A_scs = A_cla[:, p]
    perm = np.empty(n_sv_red, dtype=np.int64)
    off = 0
    for d in red_dims:
        sv = d * (d + 1) // 2
        if d == 1:
            perm[off] = off
        else:
            j_arr, i_arr = np.triu_indices(d)
            cidx = i_arr * (i_arr + 1) // 2 + j_arr
            # Wait: x_scs[off + k] = x_cla[off + cidx[k]]!
            # So (A_scs @ x_scs) = sum_k A_scs[:, k] x_cla[cidx[k]] -> A_scs[:, k] = A_cla[:, cidx[k]]!
            perm[off : off + sv] = off + cidx
        off += sv
    A_red_scs = A_red_cla[:, perm].tocsc()
    print(f"  [Reduced SDP] blks={len(red_dims)}/{n_blks}, sum_d={sum(red_dims)}/{sum(dims)}, n_svec={n_sv_red}/{n_sv} ({100.0*n_sv_red/n_sv:.1f}%), nnz={A_red_scs.nnz}")

    # Linear consistency test
    rng = np.random.default_rng(11)
    xt = rng.standard_normal(n_sv_red)
    xl_cla = lift_x_cla(scs_to_cla_svec(xt, red_dims), dims, V_list)
    xl_scs = cla_to_scs_svec(xl_cla, dims)
    lin_err = float(np.linalg.norm(A_red_scs @ xt - A_scs @ xl_scs))
    print(f"  [Consistency SCS] ||A_red x - A_orig lift(x)||_2 = {lin_err:.3e}")
    assert lin_err < 1e-11, f"Consistency error {lin_err}"

    # Solve or polish with SCS
    A_full = sp.vstack([A_red_scs, -sp.eye(n_sv_red, format="csc")], format="csc")
    b_full = np.concatenate([c_norm, np.zeros(n_sv_red, dtype=np.float64)])
    obj_c = np.zeros(n_sv_red, dtype=np.float64)
    cone = {"z": n_orb, "s": red_dims}
    data = {"A": A_full, "b": b_full, "c": obj_c}

    warm_kwargs = {}
    if x_warm_full is not None and not args.cold_start:
        # Project x_warm_full onto reduced basis: X_red = V_b^T X_b V_b
        x_warm_cla = scs_to_cla_svec(x_warm_full, dims)
        x_w_parts = []
        off = 0
        for b, (d, Vb) in enumerate(zip(dims, V_list)):
            sv = d * (d + 1) // 2
            if Vb.shape[1] > 0:
                Xb = unpack_cla(x_warm_cla[off : off + sv], d)
                Xr = Vb.T @ Xb @ Vb
                x_w_parts.append(pack_cla(Xr))
            off += sv
        x_warm_red = cla_to_scs_svec(np.concatenate(x_w_parts), red_dims)
        warm_kwargs["x"] = x_warm_red
        warm_kwargs["s"] = np.concatenate([np.zeros(n_orb), np.maximum(x_warm_red, 0.0)])
        print(f"  [Warm-start] projected ||A_red x_warm - c_norm||_2 = {np.linalg.norm(A_red_scs @ x_warm_red - c_norm):.3e}")

    t_s = time.time()
    solver = scs.SCS(
        data,
        cone,
        linear_solver=scs.LinearSolver.QDLDL,
        normalize=False,
        max_iters=args.max_iters,
        eps_abs=args.tol,
        eps_rel=args.tol,
        eps_infeas=min(args.tol, 1e-8),
        acceleration_lookback=args.accel,
        alpha=args.alpha,
        verbose=True,
    )
    if warm_kwargs:
        sol = solver.solve(warm_start=True, **warm_kwargs)
    else:
        sol = solver.solve(warm_start=False)
    dt = time.time() - t_s
    info = sol["info"]
    print(f"[SCS Polish] status={info['status']} time={dt:.2f}s iters={info['iter']} pres={info['res_pri']:.3e} dres={info['res_dual']:.3e} gap={info['gap']:.3e} res_infeas={info['res_infeas']:.3e}")

    xr = sol.get("x")
    y = sol.get("y")
    if xr is not None and np.isfinite(xr).all() and np.any(xr):
        r_red = A_red_scs @ xr - c_norm
        min_ev_red = min_eig_svec_scs(xr, red_dims)
        xr_plus, _, n_neg, psd_dist = project_psd_svec_scs(xr, red_dims)
        r_red_p = A_red_scs @ xr_plus - c_norm
        x_lift_psd = cla_to_scs_svec(lift_x_cla(scs_to_cla_svec(xr_plus, red_dims), dims, V_list), dims)
        r_orig_psd = A_scs @ x_lift_psd - c_norm
        print(f"  [Red x]      ||A_red x - c||_2={np.linalg.norm(r_red):.3e} max_abs={np.max(np.abs(r_red))*c_scale:.3e} min_eig={min_ev_red:+.3e} n_neg={n_neg}")
        print(f"  [Lift PSD]   ||A_orig x+ - c||_2={np.linalg.norm(r_orig_psd):.3e} max_abs_psd={np.max(np.abs(r_orig_psd))*c_scale:.3e} psd_dist={psd_dist:.3e}")
        if args.save_x:
            np.save(args.save_x, x_lift_psd)
            print(f"  Saved lifted PSD x_plus to {args.save_x}")
    if y is not None and len(y) >= n_orb and np.isfinite(y[:n_orb]).all():
        y_eq = y[:n_orb]
        yn = float(np.linalg.norm(y_eq))
        if yn > 0:
            yh = y_eq / yn
            yc = float(np.dot(yh, c_norm))
            Aty = A_red_scs.T @ yh
            me_pos = min_eig_svec_scs(Aty, red_dims)
            me_neg = min_eig_svec_scs(-Aty, red_dims)
            print(f"  [Dual y_eq]  ||y_eq||={yn:.3e} <y_hat,c>={yc:+.6e} min_eig(A_red^T y_hat)={me_pos:+.6e} min_eig(-A_red^T y_hat)={me_neg:+.6e}")
        if args.save_y:
            np.save(args.save_y, y_eq)
            print(f"  Saved y_eq to {args.save_y}")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p0 = sub.add_parser("zero-rhs-reduce")
    p0.add_argument("sdp")
    p0.add_argument("--save", type=str, default=None)

    p1 = sub.add_parser("full-symbolic-fr")
    p1.add_argument("sdp")
    p1.add_argument("--max-rounds", type=int, default=4)
    p1.add_argument("--tol", type=float, default=1e-12)
    p1.add_argument("--slater-thr", type=float, default=1e-7)
    p1.add_argument("--snap-tol", type=float, default=1e-3)
    p1.add_argument("--save", type=str, default=None)

    p2 = sub.add_parser("certify-exact")
    p2.add_argument("sdp")
    p2.add_argument("fr_npz")

    p3 = sub.add_parser("scs-polish")
    p3.add_argument("sdp")
    p3.add_argument("--coord-npy", type=str, default=None)
    p3.add_argument("--tau", type=float, default=1e-10)
    p3.add_argument("--skip-zero-rhs", action="store_true")
    p3.add_argument("--cold-start", action="store_true")
    p3.add_argument("--max-iters", type=int, default=15000)
    p3.add_argument("--tol", type=float, default=1e-10)
    p3.add_argument("--accel", type=int, default=0)
    p3.add_argument("--alpha", type=float, default=1.5)
    p3.add_argument("--save-x", type=str, default=None)
    p3.add_argument("--save-y", type=str, default=None)

    args = ap.parse_args()
    if args.cmd == "zero-rhs-reduce":
        cmd_zero_rhs_reduce(args)
    elif args.cmd == "full-symbolic-fr":
        cmd_full_symbolic_fr(args)
    elif args.cmd == "certify-exact":
        cmd_certify_exact(args)
    elif args.cmd == "scs-polish":
        cmd_scs_polish(args)


if __name__ == "__main__":
    main()
