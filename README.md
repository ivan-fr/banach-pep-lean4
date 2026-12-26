# Banach-Norm Smooth Interpolation and Non-Euclidean Performance Estimation

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25653005.svg)](https://doi.org/10.5281/zenodo.25653005)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.07690-blue)](https://hexagonmath.org/abs/2612.07690)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20pure--kernel%20(117%2F117)-brightgreen)](lean/BanachPEP/Audit.lean)

**Author:** Ivan Bešević (Independent Researcher)  
**Version:** `1.0.5` (December 26, 2026)  
**Preprint:** [paper/Banach_Norm_Smooth_Interpolation_PEP_Lean4.pdf](paper/Banach_Norm_Smooth_Interpolation_PEP_Lean4.pdf) (30 pages)  
**Zenodo DOI:** [`10.5281/zenodo.25653005`](https://doi.org/10.5281/zenodo.25653005) (Concept DOI: [`10.5281/zenodo.25624114`](https://doi.org/10.5281/zenodo.25624114))  
**HexagonMath:** `hexagon:2612.07690` ([hexagonmath.org/abs/2612.07690](https://hexagonmath.org/abs/2612.07690))

---

## Overview

This repository accompanies the monograph *"Banach-Norm Smooth Interpolation and Non-Euclidean Performance Estimation"*, which develops a foundational theory of smooth convex and nonconvex interpolation and Performance Estimation Problems (PEPs) in normed and Banach spaces $(E, \|\cdot\|)$—covering non-differentiable geometries such as coordinatewise SignGD ($\ell_\infty$), Gauss–Southwell coordinate descent ($\ell_1$), and spectral-norm matrix optimization (Muon, $\|\cdot\|_{\mathrm{op}}$).

### Six Core Theorems

| # | Theorem | Core Result |
|---|---|---|
| **1** | **Hilbertian Rigidity ($N=2$ vs. $N=3$)** | Pairwise Banach co-coercivity is exact for $N=2$ points in *every* normed space, yet sufficient for $N=3$ **if and only if** $\|\cdot\|$ is induced by an inner product (equivalently, $(E,\|\cdot\|)$ is a Hilbert space when $E$ is complete). |
| **2** | **Exact Banach Smooth Convex Interpolation** | In every finite-dimensional normed or reflexive Banach space $(E,\|\cdot\|)$, finite-point $\mathcal{F}_{0,L}(E,\|\cdot\|)$-interpolability is equivalent to an infinite dyadic martingale strong-convexity hierarchy $\mathcal{C}_0 \supseteq \mathcal{C}_1 \supseteq \cdots \supseteq \mathcal{C}_\infty$ (necessity in arbitrary normed spaces), collapsing at depth $0$ iff $E$ is a Hilbert space. |
| **3** | **Strict Infinitude & Depth-2 Refutation** | $\mathcal{C}_m \supsetneq \mathcal{C}_{m+1}$ holds strictly at every depth $m \ge 0$, yielding $\Theta(\log d)$ separation in $(\mathbb{R}^d,\ell_\infty)$ and $(\mathbb{R}^{d\times d},\|\cdot\|_{\mathrm{op}})$, exact zero-gap $\Theta(d)$ separation in $(\mathbb{R}^d,\ell_1)$, and concrete Depth-2 refutations (violations $1/512$ and $1/384$) of $N=1$ SignGD-SD Candidate A at $N=3, d=2$ while all Depth-1 edge inequalities hold. |
| **4** | **Two-Sided Nonconvex Failure & $\Phi_{E,L}$** | Naive norm substitution in Taylor–Hendrickx–Glineur's nonconvex 2-point bound is **both unsound** (Witness A: $f_A(x,y) = \psi_{\mathrm{roof}}(x+y) + \frac{1}{4}(x^2-y^2)$, LHS $= 1/4 > 0 =$ naive RHS) and **loose** (universal Banach Schwarz obstruction $|\alpha| \le 1/2$, sharply attained by Witness B $f_B(x,y)=\frac{1}{2}xy$). The *Banach Midpoint Conjugate* $\Phi_{E,L}$—the infimal formulation, for the linear modulus, of condition $(mg^{1,\omega})$ in Azagra & Mudarra (`arXiv:1912.13317`)—provides a universal **necessary** condition with a concave Fenchel dual, resolves both defects tightly, and collapses to the Euclidean formula iff $E$ is a Hilbert space. |
| **5** | **Breakdown of Drori–Teboulle & Over-Relaxation** | Loss of Fejér monotonicity ($\|x_k - x^*\|_\infty$ growing to $2.101R$ at $N=6$) drives certified **strict-sign** (zero tie-breaking under `sign(0)=0` SignGD and full-rank `msign(0)=0` Muon) $C^{1,1}$ dual-max lower bounds for convex $\ell_\infty$ (SignGD-SD) and spectral-norm (Muon-SD) steepest descent to **$1.394\times$** the unit-step ($\alpha = 1/L$) Drori–Teboulle benchmark $\frac{LR^2}{4N+2}$ at $N=1$ and **$2.038\times$** (exact $2.0378\times$) at $N=6$, and to **$2.066\times$** (exact $2.0656\times$, or $1.549\times$ against $\frac{LR^2}{6}$) the over-relaxed ($\alpha = 3/(2L)$) Euclidean one-step benchmark $\frac{LR^2}{8}$ (where over-relaxation *strictly degrades* worst-case error); at $N=1$ ($d=2$), the $45^\circ$ isometry $(\mathbb{R}^2,\ell_\infty)\cong(\mathbb{R}^2,\ell_1)$ transfers both $N=1$ witnesses identically to unique-max Gauss–Southwell $\ell_1$ coordinate descent. |
| **6** | **Nonconvex Exact 1D Rate & 2D/Matrix Jump** | Constant-step nonconvex SignGD has exact zero-gap 1D minimax rate $\sqrt{2L\Delta/(2N+1)}$, whereas in $d \ge 2$ (and $2\times 2$ matrices for Muon) for $N=1$, $f(x,y) = \frac{L}{4}(x^2+y^2)$ (and $f(X) = \frac{L}{4}\|X\|_F^2$) establishes the step-size-independent **lower bound** $\ge \sqrt{L\Delta}$ for **every** $\eta > 0$—attained at $x_0 = (2\sqrt{\Delta/L}, 0)$ under $\operatorname{sign}(0)=+1$, and achieving $(1-\delta)\sqrt{L\Delta}$ for every $\delta \in (0,1)$ under strictly positive gradients $x_0^{(\delta)} = \sqrt{\Delta/L}(2-\delta, \delta)$ (zero tie-breaking under `sign(0)=0` / `msign(0)=0`)—and optimizing over $\eta > 0$ yields exact minimax equality $\sqrt{L\Delta}$, jumping by $\sqrt{3/2}$ over 1D to match the textbook upper bound with zero gap. |

> **Honest scope note on Theorem 5:** The multi-step values for $N = 1,\dots,6$ in `data/banach_pep_certificates.json` are certified exact rational **lower bounds** realized by genuine globally $1$-smooth convex $C^{1,1}$ functions $f = (\max_r \phi_r)^* \in \mathcal{F}_{0,1}$; computing the exact global supremum of the infinite-depth Banach PEP for general $N \ge 1$ remains open (Section 10 of the paper).

---

## Certified Strict-Sign Multi-Step Convex Steepest-Descent Lower Bounds ($L=1, R=1$)

Every witness below has **strictly nonzero iterate gradients** ($g_{k,j} > 0$ for $j \le k$, $g_{k,j} = -10^{-6} < 0$ for $j > k$), eliminating all tie-breaking under `sign(0)=0` SignGD, full-rank `msign(0)=0` Muon, and unique-max Gauss–Southwell CD ($N=1$).

| $N$ | $\alpha$ | Euclidean Exact | Certified $f(x_N)_{\mathrm{lb}}$ | Ratio vs. Euclidean | Fejér $\|x_N\|_\infty / R$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | $1/6 \approx 0.166667$ | $0.232334$ | **1.3940x** | $1.4667$ |
| 1 | 3/2 | $1/8 = 0.125000$ | $0.258203$ | **2.0656x** | $1.8025$ |
| 2 | 1 | $1/10 = 0.100000$ | $0.162458$ | **1.6246x** | $1.6860$ |
| 3 | 1 | $1/14 \approx 0.071429$ | $0.127804$ | **1.7892x** | $1.8190$ |
| 4 | 1 | $1/18 \approx 0.055556$ | $0.104904$ | **1.8883x** | $1.9380$ |
| 5 | 1 | $1/22 \approx 0.045455$ | $0.088358$ | **1.9439x** | $2.0090$ |
| 6 | 1 | $1/26 \approx 0.038462$ | $0.078378$ | **2.0378x** | $2.1010$ |

---

## Pure-Kernel Lean 4.37.0 Verification Architecture

- **Toolchain:** `leanprover/lean4:v4.37.0` with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, and **zero compiler warnings**.
- **Exact-set axiom audit (`lean/BanachPEP/Audit.lean`):** **117 / 117** declared public theorems audited (exact set equality `declared == audited`; only standard Lean axioms `propext`, `Quot.sound`, `Classical.choice`, with 5 zero-axiom theorems).
- **Transparent foundation-vs-domain disclosure:**
  - **84 / 117 (71.8%)** domain theorems across `Norms.lean` (7), `TwoPointExact.lean` (7), `HilbertRigidity.lean` (6), `MartingaleHierarchy.lean` (14), `NonconvexPhi.lean` (9), `ConvexSDSeparation.lean` (30), `NonconvexMinimax.lean` (10), and `MainTheorem.lean` (1).
  - **33 / 117 (28.2%)** exact rational-arithmetic foundation lemmas in `RatArith.lean`.
- **Zero unbridged boolean checkers:** `checkDualMaxCert` is bridged by the universal theorem `thm5_checkDualMaxCert_sound` (proving global $1$-strong convexity of `evalDualMax cert` on $\mathbb{Q}^d$, global affine supports at all anchors, the Fenchel lower bound, and **strictly nonzero gradient signs in every step and coordinate**) and instantiated on all 7 strict-sign witnesses (`thm5_cert_n1_a1_sound` through `thm5_cert_n6_a1_sound`), complemented by `thm5_n1_gauss_southwell_unique_max` at $N=1$.
- **Non-vacuity by explicit habitation:**
  - `thm4_witnessA_satisfies_quad_bounds` and `thm4_witnessB_satisfies_quad_bounds` both prove `IsSmoothQuadBoundsLInf Q.one` universally on all of $\mathbb{Q}^2$ (formally linking both Witness A and Witness B to their gradients).
  - `thm3_hypercube_dataset_in_cone` and `thm3_hypercube_cone_depth_m_survival` concretely inhabit and instantiate `thm3_depth_m_tree_survival` on the truncated hypercube-face cone `HypercubeCone m` containing both the origin and all $2^{m+1}$ vertices of `hypercubeFaceTree m` (the exact dataset refuted at depth $m+1$ by `thm3_hypercube_depth_m_plus_1_impossible`).
- **Scope boundary:** Infinite-dimensional real-analysis steps (Fenchel–Moreau biconjugation on Banach spaces, Jordan–von Neumann, Ball–Carlen–Lieb $\ell_p$ renorming, completeness in Theorem 2 sufficiency), as well as the simplex-family ($\ell_\infty$/$\|\cdot\|_{\mathrm{op}}$, $\Theta(\log d)$) coordinate-support verification and shifted vertex-support $\psi_i,\psi_s \le h_m$ bounds in Theorem 3, are proved analytically in the manuscript (for the simplex family, Lean formalizes the universal SOS induction step `thm3_depth_m_tree_survival` and exact depth-$(m+1)$ drop arithmetic `thm3_depth_m_plus_1_exact_violation`); all algebraic, geometric, global-smoothness, hypercube-cone survival/refutation, Candidate A Depth-1/Depth-2, martingale-soundness, and rational-certificate cores are formally checked in Lean 4.

---

## Reproducing All Checks Locally

### 1. Lean 4.37.0 Build & Exact-Set Axiom Audit
```bash
cd lean
lake clean && lake build
lake env lean BanachPEP/Audit.lean
```

### 2. Independent Zero-Float Verifiers (Python & Strict ISO C99) + 18-Case Tamper Suite
```bash
# Check certificate integrity
(cd data && shasum -a 256 -c SHA256SUMS)

# Zero-float Python stdlib Fraction verifier
python3 verifiers/python/verify_banach_pep.py data/banach_pep_certificates.json

# Strict ISO C99 (zero float, zero __int128, arbitrary-precision base-10^9 BigInt/BigRat)
cc -std=c99 -Wall -Wextra -Werror -pedantic-errors -O2 \
  verifiers/c99/verify_banach_pep.c -o /tmp/verify_banach_pep
/tmp/verify_banach_pep data/banach_pep_certificates.json

# Dual 18-case negative tamper / falsifiability suite (must reject 18/18 in both)
python3 verifiers/python/test_tamper.py
```

### 3. Regenerating Figures & Compiling the Paper
```bash
python3 scripts/generate_figures.py
(cd paper && tectonic Banach_Norm_Smooth_Interpolation_PEP_Lean4.tex)
```

---

## Repository Layout

```text
banach-pep-lean4/
├── lean/
│   ├── lean-toolchain
│   ├── lakefile.lean
│   ├── BanachPEP.lean
│   └── BanachPEP/
│       ├── RatArith.lean               (33 foundation lemmas)
│       ├── Norms.lean                  (7 domain theorems)
│       ├── TwoPointExact.lean          (7 domain theorems — Theorem 1a)
│       ├── HilbertRigidity.lean        (6 domain theorems — Theorem 1b)
│       ├── MartingaleHierarchy.lean    (14 domain theorems — Theorems 2 & 3)
│       ├── NonconvexPhi.lean           (9 domain theorems — Theorem 4)
│       ├── ConvexSDSeparation.lean     (30 domain theorems — Theorem 5)
│       ├── NonconvexMinimax.lean       (10 domain theorems — Theorem 6)
│       ├── MainTheorem.lean            (1 master capstone theorem)
│       └── Audit.lean                  (exact-set 117/117 #print axioms audit)
├── data/
│   ├── banach_pep_certificates.json    (exact zero-float rational witnesses)
│   └── SHA256SUMS
├── verifiers/
│   ├── python/
│   │   ├── verify_banach_pep.py        (zero-float stdlib Fraction verifier)
│   │   └── test_tamper.py              (18-case dual negative tamper suite)
│   └── c99/
│       └── verify_banach_pep.c         (strict ISO C99, zero float, zero __int128)
├── scripts/
│   └── generate_figures.py             (4 quantitative vector PDF figures)
├── paper/
│   ├── Banach_Norm_Smooth_Interpolation_PEP_Lean4.tex
│   ├── Banach_Norm_Smooth_Interpolation_PEP_Lean4.pdf
│   └── figures/
│       ├── fig1_rigidity_and_hierarchy.pdf
│       ├── fig2_nonconvex_phi_failure.pdf
│       ├── fig3_convex_sd_separation.pdf
│       └── fig4_nonconvex_dimension_jump.pdf
├── .github/workflows/verify.yml
├── CITATION.cff
├── LICENSE
└── README.md
```

## Citation

```bibtex
@misc{besevic2026banachpep,
  author       = {Ivan Be\v{s}evi\'{c}},
  title        = {Banach-Norm Smooth Interpolation and Non-Euclidean Performance Estimation},
  year         = {2026},
  month        = dec,
  version      = {1.0.5},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25653005},
  url          = {https://doi.org/10.5281/zenodo.25653005},
  note         = {Preprint hexagon:2612.07690; Lean 4.37.0 verification archive at https://github.com/ivan-fr/banach-pep-lean4}
}
```

## License

MIT License. See [LICENSE](LICENSE).
