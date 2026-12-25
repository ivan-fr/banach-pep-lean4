#!/usr/bin/env python3
"""
Dual 18-case negative tamper / falsifiability test suite for BOTH independent
zero-float verifiers (Python stdlib Fraction AND strict ISO C99 BigRat).

Every single one of the 18 adversarial mutations MUST be rejected (non-zero exit code)
by BOTH verifiers, while the unmodified certificate MUST pass BOTH verifiers.
"""

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
CERT_PATH = ROOT / "data" / "banach_pep_certificates.json"
PY_VERIFIER = ROOT / "verifiers" / "python" / "verify_banach_pep.py"
C99_SRC = ROOT / "verifiers" / "c99" / "verify_banach_pep.c"
C99_BIN = ROOT / "verifiers" / "c99" / "verify_banach_pep"


def build_c99() -> None:
    cmd = [
        "cc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic-errors", "-O2",
        str(C99_SRC), "-o", str(C99_BIN),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print("C99 compilation failed:\n", res.stderr, file=sys.stderr)
        sys.exit(1)


def run_verifier(cmd: list[str]) -> tuple[int, str]:
    res = subprocess.run(cmd, capture_output=True, text=True)
    return res.returncode, (res.stdout + res.stderr).strip()


def make_mutations(base: dict) -> list[tuple[str, dict]]:
    muts = []

    def add(name: str, fn):
        d = copy.deepcopy(base)
        fn(d)
        muts.append((name, d))

    # 1. Unknown top-level key injection (schema strictness)
    add("01_unknown_top_level_key", lambda d: d.__setitem__("injected_key", "1/1"))
    # 2. Wrong schema version
    add("02_wrong_schema_version", lambda d: d.__setitem__("schema", "banach-pep-certificates-v0.9.0"))
    # 3. Theorem 1: drop l1_2d entry
    add("03_thm1_drop_l1_entry", lambda d: d["theorem1_rigidity_3pt"].pop())
    # 4. Theorem 1: break pairwise co-coercivity on l_inf dataset
    add("04_thm1_break_cocoercivity", lambda d: d["theorem1_rigidity_3pt"][0]["fs"].__setitem__(1, "1/4"))
    # 5. Theorem 1: inflate reported Depth-1 violation
    add("05_thm1_inflate_violation", lambda d: d["theorem1_rigidity_3pt"][0].__setitem__("violation", "3/4"))
    # 6. Theorem 3: tamper Candidate A fstar
    add("06_thm3_tamper_fstar", lambda d: d["theorem3_depth2_vs_depth1_candidate_a"]["fstar"].__setitem__(1, "1/4"))
    # 7. Theorem 3: tamper dyadic tree violation
    add("07_thm3_tamper_dyadic_viol", lambda d: d["theorem3_depth2_vs_depth1_candidate_a"]["dyadic_tree"].__setitem__("violation", "1/256"))
    # 8. Theorem 3: tamper stronger tree root_point
    add("08_thm3_tamper_stronger_root", lambda d: d["theorem3_depth2_vs_depth1_candidate_a"]["stronger_tree"]["root_point"].__setitem__(0, "20/48"))
    # 9. Theorem 4: tamper Witness A exact Phi
    add("09_thm4_tamper_witnessA_phi", lambda d: d["theorem4_nonconvex_two_sided_failure"]["witness_a_unsoundness"].__setitem__("phi_exact", "1/2"))
    # 10. Theorem 4: tamper Witness B primal witness w so Phi >= 0
    add("10_thm4_tamper_witnessB_w", lambda d: d["theorem4_nonconvex_two_sided_failure"]["witness_b_schwarz_obstruction"]["primal_witness_w"].__setitem__(1, "0/1"))
    # 11. Theorem 5: break probability sum != 1 on N=1 alpha=1
    add("11_thm5_prob_sum_not_one", lambda d: d["theorem5_convex_sd_witnesses"][0]["ps"][0].__setitem__(0, "21/23"))
    # 12. Theorem 5: non-positive probability weight on N=2
    add("12_thm5_nonpos_prob", lambda d: (
        d["theorem5_convex_sd_witnesses"][2]["ps"][0].__setitem__(0, "0"),
        d["theorem5_convex_sd_witnesses"][2]["ps"][0].__setitem__(1, "919/1000"),
    ))
    # 13. Theorem 5: break pairwise dual-max interpolation on N=3 by lowering fstar[2]
    add("13_thm5_break_interpolation_n3", lambda d: d["theorem5_convex_sd_witnesses"][3]["fstar"].__setitem__(2, "1/1000"))
    # 14. Theorem 5: inflate N=6 certified fn_lb by +1/10000
    add("14_thm5_inflate_n6_fn_lb", lambda d: d["theorem5_convex_sd_witnesses"][6].__setitem__("fn_lb", "1/10"))
    # 15. Theorem 5: tamper N=1 alpha=3/2 Fejer norm max_x_norm
    add("15_thm5_tamper_max_x_norm", lambda d: d["theorem5_convex_sd_witnesses"][1].__setitem__("max_x_norm", "1/1"))
    # 16. Theorem 6: tamper 1D exact minimax squared rate
    add("16_thm6_tamper_1d_minimax_sq", lambda d: d["theorem6_nonconvex_dimension_jump"].__setitem__("exact_1d_minimax_sq", "1/1"))
    # 17. Theorem 5: zero out an upper-triangular gradient entry (tests strict-sign / zero-tie-breaking guard!)
    add("17_thm5_zero_grad_upper_tie", lambda d: d["theorem5_convex_sd_witnesses"][0]["gs"][1].__setitem__(1, "0"))
    # 18. Theorem 5: zero out a lower-triangular gradient entry (tests strict-sign / zero-tie-breaking guard!)
    add("18_thm5_zero_grad_lower_tie", lambda d: d["theorem5_convex_sd_witnesses"][0]["gs"][1].__setitem__(0, "0"))

    return muts


def main() -> int:
    build_c99()
    base = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    # Baseline must pass BOTH verifiers
    py_rc, py_out = run_verifier([sys.executable, str(PY_VERIFIER), str(CERT_PATH)])
    c_rc, c_out = run_verifier([str(C99_BIN), str(CERT_PATH)])
    if py_rc != 0 or c_rc != 0:
        print(f"Baseline FAILED: py_rc={py_rc} ({py_out}), c_rc={c_rc} ({c_out})", file=sys.stderr)
        return 1
    print(f"Baseline PASS:\n  Python: {py_out}\n  C99:    {c_out}")

    muts = make_mutations(base)
    py_rejected = 0
    c_rejected = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        for name, mutated in muts:
            p = Path(tmpdir) / f"{name}.json"
            p.write_text(json.dumps(mutated), encoding="utf-8")
            prc, _ = run_verifier([sys.executable, str(PY_VERIFIER), str(p)])
            crc, _ = run_verifier([str(C99_BIN), str(p)])
            ok_py = prc != 0
            ok_c = crc != 0
            if ok_py:
                py_rejected += 1
            if ok_c:
                c_rejected += 1
            status = "PASS (both rejected)" if (ok_py and ok_c) else f"FAIL (py_rc={prc}, c_rc={crc})"
            print(f"  [{name:32s}] {status}")

    print(f"\nTamper summary: Python {py_rejected}/{len(muts)}, C99 {c_rejected}/{len(muts)}")
    if py_rejected != len(muts) or c_rejected != len(muts):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
