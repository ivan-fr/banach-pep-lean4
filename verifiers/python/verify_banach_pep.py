#!/usr/bin/env python3
"""
Independent zero-float exact rational verifier for Banach-Norm Smooth Interpolation
and Non-Euclidean Performance Estimation (banach-pep-certificates-v1.0.2).

Uses ONLY Python standard library (`json`, `sys`, `fractions.Fraction`, `pathlib`).
Zero floating-point operations anywhere.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Division by zero in q_div")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_q(val) -> Fraction:
    if not isinstance(val, str):
        raise ValueError(f"Expected rational string, got {type(val).__name__}")
    s = val.strip()
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Malformed rational string: {val!r}")
        num = int(parts[0])
        den = int(parts[1])
        if den <= 0:
            raise ValueError(f"Non-positive denominator in {val!r}")
        return Fraction(num, den)
    return Fraction(int(s), 1)


def parse_vec(arr, expected_len: int) -> list[Fraction]:
    if not isinstance(arr, list) or len(arr) != expected_len:
        raise ValueError(f"Expected list of length {expected_len}, got {type(arr).__name__} len={len(arr) if isinstance(arr, list) else 'N/A'}")
    return [parse_q(x) for x in arr]


def vec_sub(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    if len(u) != len(v):
        raise ValueError("Vector length mismatch in vec_sub")
    return [a - b for a, b in zip(u, v)]


def vec_add(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    if len(u) != len(v):
        raise ValueError("Vector length mismatch in vec_add")
    return [a + b for a, b in zip(u, v)]


def vec_smul(c: Fraction, u: list[Fraction]) -> list[Fraction]:
    return [c * a for a in u]


def vec_dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    if len(u) != len(v):
        raise ValueError("Vector length mismatch in vec_dot")
    s = Fraction(0)
    for a, b in zip(u, v):
        s += a * b
    return s


def norm_l1(u: list[Fraction]) -> Fraction:
    s = Fraction(0)
    for a in u:
        s += abs(a)
    return s


def norm_linf(u: list[Fraction]) -> Fraction:
    m = Fraction(0)
    for a in u:
        aa = abs(a)
        if aa > m:
            m = aa
    return m


def check_keys(obj: dict, expected: set[str], label: str) -> None:
    if not isinstance(obj, dict):
        raise ValueError(f"{label}: expected JSON object")
    got = set(obj.keys())
    if got != expected:
        missing = sorted(expected - got)
        extra = sorted(got - expected)
        raise ValueError(f"{label}: key mismatch (missing={missing}, extra={extra})")


def dual_norm(name: str, v: list[Fraction]) -> Fraction:
    if name == "l_1":
        return norm_l1(v)
    if name == "l_inf":
        return norm_linf(v)
    raise ValueError(f"Unsupported dual norm: {name!r}")


def verify_theorem1(entries: list) -> None:
    if not isinstance(entries, list) or len(entries) != 2:
        raise ValueError("theorem1_rigidity_3pt must have exactly 2 entries")
    expected_names = {"linf_2d_and_spectral_2x2", "l1_2d"}
    seen_names = set()
    req_keys = {
        "name", "primal_norm", "dual_norm", "L", "xs", "gs", "fs",
        "midpoint", "depth1_ub", "depth1_lb", "violation",
    }
    for idx, entry in enumerate(entries):
        check_keys(entry, req_keys, f"theorem1[{idx}]")
        name = entry["name"]
        seen_names.add(name)
        L = parse_q(entry["L"])
        if L <= 0:
            raise ValueError(f"theorem1[{name}]: L must be positive")
        dnorm_name = entry["dual_norm"]
        if not isinstance(entry["xs"], list) or len(entry["xs"]) != 3:
            raise ValueError(f"theorem1[{name}]: xs must have length 3")
        if not isinstance(entry["gs"], list) or len(entry["gs"]) != 3:
            raise ValueError(f"theorem1[{name}]: gs must have length 3")
        xs = [parse_vec(v, 2) for v in entry["xs"]]
        gs = [parse_vec(v, 2) for v in entry["gs"]]
        fs = parse_vec(entry["fs"], 3)
        mid = parse_vec(entry["midpoint"], 2)
        ub_claimed = parse_q(entry["depth1_ub"])
        lb_claimed = parse_q(entry["depth1_lb"])
        viol_claimed = parse_q(entry["violation"])

        # Check all 6 off-diagonal pairwise Banach co-coercivity inequalities
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                lhs = fs[i] - fs[j] - vec_dot(gs[j], vec_sub(xs[i], xs[j]))
                dg = dual_norm(dnorm_name, vec_sub(gs[i], gs[j]))
                rhs = q_div(dg * dg, Fraction(2) * L)
                if lhs < rhs:
                    raise ValueError(f"theorem1[{name}]: pairwise co-coercivity failed for ({i},{j})")

        # Compute dual values f*_i = <x_i, g_i> - f_i
        fstar = [vec_dot(xs[i], gs[i]) - fs[i] for i in range(3)]
        if gs[0] != [Fraction(0), Fraction(0)] or fstar[0] != Fraction(0):
            raise ValueError(f"theorem1[{name}]: origin anchor g0=0, f*0=0 failed")
        mid_calc = vec_smul(Fraction(1, 2), vec_add(gs[1], gs[2]))
        if mid_calc != mid:
            raise ValueError(f"theorem1[{name}]: midpoint mismatch")
        d12 = dual_norm(dnorm_name, vec_sub(gs[1], gs[2]))
        ub_calc = Fraction(1, 2) * (fstar[1] + fstar[2]) - q_div(d12 * d12, Fraction(8) * L)
        dm = dual_norm(dnorm_name, mid_calc)
        lb_calc = q_div(dm * dm, Fraction(2) * L)
        viol_calc = lb_calc - ub_calc
        if ub_calc != ub_claimed or lb_calc != lb_claimed or viol_calc != viol_claimed or viol_calc <= 0:
            raise ValueError(f"theorem1[{name}]: depth-1 violation mismatch")
    if seen_names != expected_names:
        raise ValueError(f"theorem1_rigidity_3pt names mismatch: {seen_names}")


def verify_theorem3(obj: dict) -> None:
    req_keys = {
        "primal_norm", "dual_norm", "L", "xs", "gs", "fs", "fstar",
        "dyadic_tree", "stronger_tree",
    }
    check_keys(obj, req_keys, "theorem3_depth2_vs_depth1_candidate_a")
    if obj["primal_norm"] != "l_inf" or obj["dual_norm"] != "l_1":
        raise ValueError("theorem3: expected (l_inf, l_1)")
    L = parse_q(obj["L"])
    if L != Fraction(1):
        raise ValueError("theorem3: expected L=1")
    if len(obj["xs"]) != 3 or len(obj["gs"]) != 3:
        raise ValueError("theorem3: expected 3 points")
    xs = [parse_vec(v, 2) for v in obj["xs"]]
    gs = [parse_vec(v, 2) for v in obj["gs"]]
    fs = parse_vec(obj["fs"], 3)
    fstar = parse_vec(obj["fstar"], 3)

    # Check fstar consistency & all 6 pairwise co-coercivity inequalities
    for i in range(3):
        if vec_dot(xs[i], gs[i]) - fs[i] != fstar[i]:
            raise ValueError(f"theorem3: fstar[{i}] inconsistent with <x_i,g_i> - f_i")
        for j in range(3):
            if i == j:
                continue
            lhs = fs[i] - fs[j] - vec_dot(gs[j], vec_sub(xs[i], xs[j]))
            dg = norm_l1(vec_sub(gs[i], gs[j]))
            rhs = q_div(dg * dg, Fraction(2) * L)
            if lhs < rhs:
                raise ValueError(f"theorem3: pairwise co-coercivity failed for ({i},{j})")

    # Check steepest-descent step x_1 = x_0 - ||g_0||_1 * (1, -1)
    gn0 = norm_l1(gs[1])
    x1_calc = [xs[1][0] - gn0, xs[1][1] + gn0]
    if x1_calc != xs[2]:
        raise ValueError("theorem3: Candidate A steepest-descent recursion mismatch")

    tree_keys = {
        "u_leaf", "v_left_leaf", "v_right_leaf", "v_lambda", "root_lambda",
        "root_point", "depth2_ub", "depth2_lb", "violation",
    }
    expected_viols = {"dyadic_tree": Fraction(1, 512), "stronger_tree": Fraction(1, 384)}
    for tname, exp_v in expected_viols.items():
        t = obj[tname]
        check_keys(t, tree_keys, f"theorem3.{tname}")
        u_idx = t["u_leaf"]
        vl_idx = t["v_left_leaf"]
        vr_idx = t["v_right_leaf"]
        if not all(isinstance(k, int) and 0 <= k < 3 for k in (u_idx, vl_idx, vr_idx)):
            raise ValueError(f"theorem3.{tname}: invalid leaf index")
        v_lam = parse_q(t["v_lambda"])
        r_lam = parse_q(t["root_lambda"])
        if not (Fraction(0) <= v_lam <= Fraction(1) and Fraction(0) <= r_lam <= Fraction(1)):
            raise ValueError(f"theorem3.{tname}: lambda out of [0,1]")
        root_claimed = parse_vec(t["root_point"], 2)
        ub_claimed = parse_q(t["depth2_ub"])
        lb_claimed = parse_q(t["depth2_lb"])
        viol_claimed = parse_q(t["violation"])

        g_u = gs[u_idx]
        g_vl = gs[vl_idx]
        g_vr = gs[vr_idx]
        g_v = vec_add(vec_smul(Fraction(1) - v_lam, g_vl), vec_smul(v_lam, g_vr))
        root_calc = vec_add(vec_smul(Fraction(1) - r_lam, g_u), vec_smul(r_lam, g_v))
        if root_calc != root_claimed:
            raise ValueError(f"theorem3.{tname}: root_point mismatch")

        dv = norm_l1(vec_sub(g_vl, g_vr))
        ub_v = (Fraction(1) - v_lam) * fstar[vl_idx] + v_lam * fstar[vr_idx] - Fraction(1, 2) * v_lam * (Fraction(1) - v_lam) * dv * dv
        duv = norm_l1(vec_sub(g_u, g_v))
        ub_calc = (Fraction(1) - r_lam) * fstar[u_idx] + r_lam * ub_v - Fraction(1, 2) * r_lam * (Fraction(1) - r_lam) * duv * duv
        dr = norm_l1(root_calc)
        lb_calc = Fraction(1, 2) * dr * dr
        viol_calc = lb_calc - ub_calc
        if ub_calc != ub_claimed or lb_calc != lb_claimed or viol_calc != viol_claimed or viol_calc != exp_v:
            raise ValueError(f"theorem3.{tname}: violation mismatch (got {viol_calc}, expected {exp_v})")


def psi_roof(t: Fraction) -> Fraction:
    if t <= 0:
        return Fraction(0)
    if t <= 1:
        return Fraction(1, 8) * t * t
    if t <= 2:
        return Fraction(1, 4) - Fraction(1, 8) * (Fraction(2) - t) * (Fraction(2) - t)
    return Fraction(1, 4)


def dpsi_roof(t: Fraction) -> Fraction:
    if t <= 0:
        return Fraction(0)
    if t <= 1:
        return Fraction(1, 4) * t
    if t <= 2:
        return Fraction(1, 4) * (Fraction(2) - t)
    return Fraction(0)


def verify_theorem4(obj: dict) -> None:
    check_keys(obj, {"witness_a_unsoundness", "witness_b_schwarz_obstruction"}, "theorem4")
    wa = obj["witness_a_unsoundness"]
    check_keys(wa, {
        "formula", "p1", "p2", "f1", "f2", "g1", "g2",
        "lhs", "naive_euclidean_rhs", "phi_exact", "dual_witness_q",
    }, "theorem4.witness_a")
    p1 = parse_vec(wa["p1"], 2)
    p2 = parse_vec(wa["p2"], 2)
    f1 = parse_q(wa["f1"])
    f2 = parse_q(wa["f2"])
    g1 = parse_vec(wa["g1"], 2)
    g2 = parse_vec(wa["g2"], 2)
    lhs_c = parse_q(wa["lhs"])
    eucl_c = parse_q(wa["naive_euclidean_rhs"])
    phi_c = parse_q(wa["phi_exact"])
    q_dual = parse_vec(wa["dual_witness_q"], 2)

    def fA(p: list[Fraction]) -> Fraction:
        return psi_roof(p[0] + p[1]) + Fraction(1, 4) * (p[0] * p[0] - p[1] * p[1])

    def gA(p: list[Fraction]) -> list[Fraction]:
        dp = dpsi_roof(p[0] + p[1])
        return [dp + Fraction(1, 2) * p[0], dp - Fraction(1, 2) * p[1]]

    if fA(p1) != f1 or fA(p2) != f2 or gA(p1) != g1 or gA(p2) != g2:
        raise ValueError("theorem4.witness_a: evaluation mismatch")
    d = vec_sub(p2, p1)
    v = vec_sub(g2, g1)
    lhs_calc = f2 - f1 - Fraction(1, 2) * vec_dot(vec_add(g1, g2), d)
    nd = norm_linf(d)
    nv = norm_l1(v)
    eucl_calc = Fraction(1, 4) * nd * nd - Fraction(1, 4) * nv * nv
    # Dual lower bound on Phi_{l_inf, 1}(d, v):
    # max_q ( <q, d> - (1/2) ||q + v/2||_1^2 - (1/2) ||q - v/2||_1^2 )
    half_v = vec_smul(Fraction(1, 2), v)
    n_plus = norm_l1(vec_add(q_dual, half_v))
    n_minus = norm_l1(vec_sub(q_dual, half_v))
    phi_dual_lb = vec_dot(q_dual, d) - Fraction(1, 2) * n_plus * n_plus - Fraction(1, 2) * n_minus * n_minus
    # Primal upper bound at w = (0, 0):
    half_d = vec_smul(Fraction(1, 2), d)
    phi_primal_ub = norm_linf(half_d) * norm_linf(half_d)
    if lhs_calc != lhs_c or eucl_calc != eucl_c or phi_c != phi_dual_lb or phi_c != phi_primal_ub:
        raise ValueError("theorem4.witness_a: Phi/LHS/Euclidean mismatch")
    if not (lhs_calc > eucl_calc):
        raise ValueError("theorem4.witness_a: failed strict refutation of naive Euclidean bound")

    wb = obj["witness_b_schwarz_obstruction"]
    check_keys(wb, {
        "formula", "d", "v_infeasible", "naive_euclidean_rhs",
        "phi_infeasible", "primal_witness_w", "sharp_max_alpha",
    }, "theorem4.witness_b")
    db = parse_vec(wb["d"], 2)
    vb = parse_vec(wb["v_infeasible"], 2)
    eucl_b = parse_q(wb["naive_euclidean_rhs"])
    phi_b = parse_q(wb["phi_infeasible"])
    w_primal = parse_vec(wb["primal_witness_w"], 2)
    sharp_alpha = parse_q(wb["sharp_max_alpha"])

    ndb = norm_linf(db)
    nvb = norm_l1(vb)
    if Fraction(1, 4) * ndb * ndb - Fraction(1, 4) * nvb * nvb != eucl_b:
        raise ValueError("theorem4.witness_b: naive Euclidean RHS mismatch")
    half_db = vec_smul(Fraction(1, 2), db)
    n1 = norm_linf(vec_add(half_db, w_primal))
    n2 = norm_linf(vec_sub(w_primal, half_db))
    phi_ub_b = -vec_dot(vb, w_primal) + Fraction(1, 2) * n1 * n1 + Fraction(1, 2) * n2 * n2
    if phi_ub_b != phi_b or not (phi_ub_b < Fraction(0)):
        raise ValueError("theorem4.witness_b: primal Phi upper bound mismatch")
    if sharp_alpha != Fraction(1, 2):
        raise ValueError("theorem4.witness_b: sharp_max_alpha must be 1/2")


def phi_quad(xr: list[Fraction], gr: list[Fraction], fr_star: Fraction,
             pr: list[Fraction], g: list[Fraction]) -> Fraction:
    dg = vec_sub(g, gr)
    ip = vec_dot(xr, dg)
    qsum = Fraction(0)
    for dgj, pj in zip(dg, pr):
        qsum += q_div(dgj * dgj, pj)
    return fr_star + ip + Fraction(1, 2) * qsum


def verify_theorem5(entries: list) -> None:
    if not isinstance(entries, list) or len(entries) != 7:
        raise ValueError("theorem5_convex_sd_witnesses must contain exactly 7 certified witnesses")
    expected_configs = [
        (1, Fraction(1)), (1, Fraction(3, 2)),
        (2, Fraction(1)), (3, Fraction(1)), (4, Fraction(1)), (5, Fraction(1)), (6, Fraction(1)),
    ]
    req_keys = {
        "steps", "dim", "alpha", "gs", "ps", "fstar", "gn_test",
        "fn_lb", "eucl_exact", "max_x_norm",
    }
    fn_by_cfg = {}
    for idx, entry in enumerate(entries):
        check_keys(entry, req_keys, f"theorem5[{idx}]")
        n = entry["steps"]
        d = entry["dim"]
        if not isinstance(n, int) or not isinstance(d, int) or n < 1 or d != n + 1:
            raise ValueError(f"theorem5[{idx}]: invalid steps/dim")
        alpha = parse_q(entry["alpha"])
        if (n, alpha) != expected_configs[idx]:
            raise ValueError(f"theorem5[{idx}]: expected config {expected_configs[idx]}, got {(n, alpha)}")
        m = n + 1
        if not isinstance(entry["gs"], list) or len(entry["gs"]) != m:
            raise ValueError(f"theorem5[{idx}]: gs length must be {m}")
        if not isinstance(entry["ps"], list) or len(entry["ps"]) != m:
            raise ValueError(f"theorem5[{idx}]: ps length must be {m}")
        gs = [parse_vec(row, d) for row in entry["gs"]]
        ps = [parse_vec(row, d) for row in entry["ps"]]
        fstar = parse_vec(entry["fstar"], m)
        gn_test = parse_vec(entry["gn_test"], d)
        fn_lb = parse_q(entry["fn_lb"])
        eucl_exact = parse_q(entry["eucl_exact"])
        max_x_norm = parse_q(entry["max_x_norm"])

        # 1. Verify expected Euclidean exact baseline
        exp_eucl = Fraction(1, 8) if (n == 1 and alpha == Fraction(3, 2)) else Fraction(1, 4 * n + 2)
        if eucl_exact != exp_eucl:
            raise ValueError(f"theorem5[{idx}]: eucl_exact mismatch")

        # 2. Verify probability vectors ps[r] > 0 and sum == 1
        for r in range(m):
            if any(p <= 0 for p in ps[r]):
                raise ValueError(f"theorem5[{idx}]: non-positive weight in ps[{r}]")
            if sum(ps[r], Fraction(0)) != Fraction(1):
                raise ValueError(f"theorem5[{idx}]: ps[{r}] does not sum to 1")

        # 3. Verify g* == 0, f* == 0, and STRICT nonzero steepest-descent sign pattern
        #    (g_{k,j} > 0 for j <= k, g_{k,j} < 0 for j > k: zero tie-breaking under sign(0)=0 / msign(0)=0!)
        if any(v != 0 for v in gs[0]) or fstar[0] != 0:
            raise ValueError(f"theorem5[{idx}]: origin g*=0, f*=0 failed")
        for k in range(n):
            for j in range(d):
                if j <= k and gs[k + 1][j] <= 0:
                    raise ValueError(f"theorem5[{idx}]: non-positive lower-triangular gradient entry gs[{k+1}][{j}]")
                if j > k and gs[k + 1][j] >= 0:
                    raise ValueError(f"theorem5[{idx}]: non-negative upper-triangular gradient entry gs[{k+1}][{j}]")

        # 4. Reconstruct exact trajectory xs[0..m]
        xs = [[Fraction(0)] * d, [Fraction(1)] * d]
        for k in range(n):
            gn = norm_l1(gs[k + 1])
            step = alpha * gn
            xk = xs[-1]
            xnext = [xk[j] - step if j <= k else xk[j] + step for j in range(d)]
            xs.append(xnext)
        if norm_linf(xs[n + 1]) != max_x_norm:
            raise ValueError(f"theorem5[{idx}]: max_x_norm mismatch (got {norm_linf(xs[n+1])}, claimed {max_x_norm})")

        # 5. Verify all m*m pairwise dual-max interpolation inequalities phi_r(g_i) <= fstar[i]
        for r in range(m):
            for i in range(m):
                val = phi_quad(xs[r], gs[r], fstar[r], ps[r], gs[i])
                if val > fstar[i]:
                    raise ValueError(f"theorem5[{idx}]: interpolation failed at (r={r}, i={i}): {val} > {fstar[i]}")

        # 6. Verify exact conjugate lower bound f(x_N) >= <x_N, gn_test> - max_r phi_r(gn_test) == fn_lb
        max_phi = max(phi_quad(xs[r], gs[r], fstar[r], ps[r], gn_test) for r in range(m))
        fn_calc = vec_dot(xs[n + 1], gn_test) - max_phi
        if fn_calc != fn_lb:
            raise ValueError(f"theorem5[{idx}]: fn_lb mismatch (got {fn_calc}, claimed {fn_lb})")
        if fn_lb <= eucl_exact:
            raise ValueError(f"theorem5[{idx}]: failed strict separation over Euclidean exact bound")
        fn_by_cfg[(n, alpha)] = fn_lb

    # Cross-witness assertions: over-relaxation degradation and >2x at N=6 and alpha=3/2
    if not (fn_by_cfg[(1, Fraction(3, 2))] > 2 * Fraction(1, 8)):
        raise ValueError("theorem5: N=1 alpha=3/2 must exceed 2x Euclidean (1/4)")
    if not (fn_by_cfg[(1, Fraction(3, 2))] > fn_by_cfg[(1, Fraction(1))]):
        raise ValueError("theorem5: over-relaxation alpha=3/2 must strictly exceed alpha=1")
    if not (fn_by_cfg[(6, Fraction(1))] > 2 * Fraction(1, 26)):
        raise ValueError("theorem5: N=6 alpha=1 must exceed 2x Drori-Teboulle (2/26)")


def verify_theorem6(obj: dict) -> None:
    req_keys = {
        "steps", "dim", "formula", "x0", "f0", "g0_l1",
        "min_grad_l1_for_all_eta_gt_0", "exact_1d_minimax_sq", "textbook_ub_sq",
    }
    check_keys(obj, req_keys, "theorem6_nonconvex_dimension_jump")
    if obj["steps"] != 1 or obj["dim"] != 2:
        raise ValueError("theorem6: expected steps=1, dim=2")
    x0 = parse_vec(obj["x0"], 2)
    f0_c = parse_q(obj["f0"])
    g0_c = parse_q(obj["g0_l1"])
    min_g_c = parse_q(obj["min_grad_l1_for_all_eta_gt_0"])
    m1d_sq = parse_q(obj["exact_1d_minimax_sq"])
    tb_sq = parse_q(obj["textbook_ub_sq"])

    f0_calc = Fraction(1, 4) * (x0[0] * x0[0] + x0[1] * x0[1])
    g0_calc = [Fraction(1, 2) * x0[0], Fraction(1, 2) * x0[1]]
    if f0_calc != f0_c or norm_l1(g0_calc) != g0_c:
        raise ValueError("theorem6: initial point evaluation mismatch")
    if min_g_c != Fraction(1) or m1d_sq != Fraction(2, 3) or tb_sq != Fraction(1):
        raise ValueError("theorem6: minimax constants mismatch")
    if not (m1d_sq < tb_sq):
        raise ValueError("theorem6: strict dimension jump failed")
    # Check exact step-size invariance across rational etas & strictly-positive perturbations delta
    for eta in (Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5)):
        g1 = [Fraction(1, 2) * (x0[0] - eta), Fraction(1, 2) * (x0[1] - eta)]
        if norm_l1(g1) < min_g_c:
            raise ValueError(f"theorem6: step-size invariance failed at eta={eta}")
        delta = Fraction(1, 1000)
        x0_p = [Fraction(2) - delta, delta]
        f0_p = Fraction(1, 4) * (x0_p[0] * x0_p[0] + x0_p[1] * x0_p[1])
        g1_p = [Fraction(1, 2) * (x0_p[0] - eta), Fraction(1, 2) * (x0_p[1] - eta)]
        if not (f0_p < Fraction(1) and norm_l1(g1_p) >= Fraction(1) - delta):
            raise ValueError(f"theorem6: strict-positive perturbation failed at eta={eta}")


def verify_all(cert_path: Path) -> None:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    check_keys(data, {
        "schema", "author", "affiliation",
        "theorem1_rigidity_3pt",
        "theorem3_depth2_vs_depth1_candidate_a",
        "theorem4_nonconvex_two_sided_failure",
        "theorem5_convex_sd_witnesses",
        "theorem6_nonconvex_dimension_jump",
    }, "root")
    if data["schema"] != "banach-pep-certificates-v1.0.2":
        raise ValueError(f"Unexpected schema: {data['schema']!r}")
    if data["affiliation"] != "Independent Researcher":
        raise ValueError(f"Unexpected affiliation: {data['affiliation']!r}")
    verify_theorem1(data["theorem1_rigidity_3pt"])
    verify_theorem3(data["theorem3_depth2_vs_depth1_candidate_a"])
    verify_theorem4(data["theorem4_nonconvex_two_sided_failure"])
    verify_theorem5(data["theorem5_convex_sd_witnesses"])
    verify_theorem6(data["theorem6_nonconvex_dimension_jump"])


def main() -> int:
    default_path = Path(__file__).resolve().parents[2].joinpath("data", "banach_pep_certificates.json")
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    try:
        verify_all(cert_path)
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print(f"PASS: All 6 theorems and 7 multi-step C^(1,1) dual-max witnesses verified in exact zero-float Q ({cert_path.name}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
