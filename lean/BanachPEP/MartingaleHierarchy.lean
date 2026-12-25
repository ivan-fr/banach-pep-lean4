/-
  BanachPEP/MartingaleHierarchy.lean
  Theorems 2 and 3 — Exact Banach-Space Martingale Strong-Convexity Interpolation
  Hierarchy, Strict Infinitude (C_0 > C_1 > C_2 > ...), and Exact Depth-2 Refutation
  of Candidate A (N=1 SignGD-SD at f(x_1) = 1/4).

  Includes:
  1. Arbitrary-depth `MartingaleTree` inductive type and universal soundness theorem
     (Theorem 2, necessity direction): for EVERY (1/L)-strongly convex phi on ANY
     normed space and EVERY finite binary martingale tree T of arbitrary depth,
         phi (root T) <= expectedLeafVal phi T - (1/(2L)) * expectedQuadVar T.
  2. Exact SOS identity:
         (1 - lam)*a + lam*b - lam*(1 - lam)*(a + b)^2
           = (1 - lam)*a*(1 - a) + lam*b*(1 - b) + ((1 - lam)*a - lam*b)^2 >= 0
     for all a, b, lam in [0, 1].
  3. Universal proof by induction on depth m : Nat of the strict infinite hierarchy
     separation (Theorem 3): at level c_m = (m + 1)/2, EVERY depth <= m martingale
     satisfies the bound h_m(g) >= (1/2) ||g||^2, while the complete balanced dyadic
     tree of depth (m + 1) yields exact violation 1/2 > 0 (for ALL m : Nat!).
  4. Exact Depth-2 vs Depth-1 separation on N=1 SignGD-SD (Candidate A, f_1 = 1/4):
     universally refuting ANY 1-strongly convex phi via both the clean dyadic tree
     (violation 1/512) and the stronger tree (violation 1/384), while verifying all 6
     pairwise co-coercivity and edge-level Depth-1 bounds.
-/
import BanachPEP.HilbertRigidity

namespace BanachPEP

open Q

namespace MartingaleHierarchy

/-- General (1/L)-strong convexity of a function `phi : E -> Q` with respect to
    a distance/norm `dist : E -> E -> Q` and convex combination `mix : Q -> E -> E -> E`. -/
def IsStronglyConvex {E : Type} (mix : Q → E → E → E) (dist : E → E → Q)
    (mu : Q) (phi : E → Q) : Prop :=
  ∀ (lam : Q) (u v : E), Q.zero ≤ lam → lam ≤ Q.one →
    phi (mix lam u v) ≤
      (Q.one - lam) * phi u + lam * phi v
      - Q.mk' 1 2 * mu * (lam * (Q.one - lam)) * Q.sq (dist u v)

/-- Finite-depth dyadic Banach-valued martingale represented as a weighted binary tree.
    Each internal node stores split weight `lam in [0, 1]` and left/right sub-martingales. -/
inductive MartingaleTree (E : Type) where
  | leaf (g : E)
  | split (lam : Q) (h0 : Q.zero ≤ lam) (h1 : lam ≤ Q.one)
      (left : MartingaleTree E) (right : MartingaleTree E)

namespace MartingaleTree

def depth {E : Type} : MartingaleTree E → Nat
  | leaf _ => 0
  | split _ _ _ l r => 1 + Nat.max (depth l) (depth r)

/-- Root value M_0 = E[M_k] of the martingale. -/
def root {E : Type} (mix : Q → E → E → E) : MartingaleTree E → E
  | leaf g => g
  | split lam _ _ l r => mix lam (root mix l) (root mix r)

/-- Expected leaf value E[phi(M_k)]. -/
def expectedVal {E : Type} (phi : E → Q) : MartingaleTree E → Q
  | leaf g => phi g
  | split lam _ _ l r => (Q.one - lam) * expectedVal phi l + lam * expectedVal phi r

/-- Total expected quadratic variation sum_{t=0}^{k-1} E[||M_{t+1} - M_t||_*^2],
    using the exact identity E[||M_1 - M_0||_*^2] = lam*(1-lam)*||u - v||_*^2. -/
def expectedQuadVar {E : Type} (mix : Q → E → E → E) (dist : E → E → Q) : MartingaleTree E → Q
  | leaf _ => Q.zero
  | split lam _ _ l r =>
      lam * (Q.one - lam) * Q.sq (dist (root mix l) (root mix r))
      + ((Q.one - lam) * expectedQuadVar mix dist l + lam * expectedQuadVar mix dist r)

end MartingaleTree

/-- THEOREM 2 (Universal Martingale Strong-Convexity Soundness):
    For EVERY normed space (E, mix, dist), EVERY mu >= 0, EVERY mu-strongly convex
    function phi : E -> Q, and EVERY finite-depth dyadic martingale tree T of arbitrary depth:
      phi (root T) <= E[phi(M_k)] - (mu / 2) * sum_t E[||M_{t+1} - M_t||_*^2]. -/
theorem thm2_martingale_tree_soundness
    {E : Type} (mix : Q → E → E → E) (dist : E → E → Q)
    (mu : Q) (phi : E → Q)
    (hsc : IsStronglyConvex mix dist mu phi)
    (T : MartingaleTree E) :
    phi (MartingaleTree.root mix T)
      ≤ MartingaleTree.expectedVal phi T
        - Q.mk' 1 2 * mu * MartingaleTree.expectedQuadVar mix dist T := by
  induction T with
  | leaf g =>
    unfold MartingaleTree.root MartingaleTree.expectedVal MartingaleTree.expectedQuadVar
    apply Q.le_of_eqv
    unfold Q.eqv Q.zero
    change (phi g).num * (((phi g).den * ((2 * mu.den) * 1) : Nat) : Int)
         = ((phi g).num * (((2 * mu.den) * 1 : Nat) : Int) + (-(1 * mu.num * 0)) * ((phi g).den : Int)) * ((phi g).den : Int)
    simp only [Int.natCast_mul]
    grind
  | split lam h0 h1 l r ihl ihr =>
    unfold MartingaleTree.root MartingaleTree.expectedVal MartingaleTree.expectedQuadVar
    have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr h1
    have hstep := hsc lam (MartingaleTree.root mix l) (MartingaleTree.root mix r) h0 h1
    have hl' := Q.mul_le_mul_of_nonneg_left homl ihl
    have hr' := Q.mul_le_mul_of_nonneg_left h0 ihr
    have hsum := Q.add_le_add hl' hr'
    have hcomb := Q.le_trans hstep (Q.add_le_add hsum (Q.le_refl _))
    -- Rearrange algebraically:
    -- ((1-l)*(el - c*ql) + l*(er - c*qr)) - c*(l*(1-l)*d^2) == ((1-l)*el + l*er) - c*(l*(1-l)*d^2 + ((1-l)*ql + l*qr))
    let c := Q.mk' 1 2 * mu
    let el := MartingaleTree.expectedVal phi l
    let er := MartingaleTree.expectedVal phi r
    let ql := MartingaleTree.expectedQuadVar mix dist l
    let qr := MartingaleTree.expectedQuadVar mix dist r
    let d2 := Q.sq (dist (MartingaleTree.root mix l) (MartingaleTree.root mix r))
    have hident : Q.eqv
        (((Q.one - lam) * (el - c * ql) + lam * (er - c * qr)) - c * (lam * (Q.one - lam)) * d2)
        (((Q.one - lam) * el + lam * er) - c * (lam * (Q.one - lam) * d2 + ((Q.one - lam) * ql + lam * qr))) := by
      unfold Q.eqv
      -- Clear denominators by polynomial identity in Z
      let oml := Q.one - lam
      change (((oml.num * (el.num * ((c.den * ql.den : Nat) : Int) + (-(c.num * ql.num)) * (el.den : Int)))
                * ((lam.den * (er.den * (c.den * qr.den)) : Nat) : Int)
               + (lam.num * (er.num * ((c.den * qr.den : Nat) : Int) + (-(c.num * qr.num)) * (er.den : Int)))
                * ((oml.den * (el.den * (c.den * ql.den)) : Nat) : Int))
              * (((c.den * (lam.den * oml.den)) * d2.den : Nat) : Int)
              + (-(c.num * (lam.num * oml.num) * d2.num))
                * (((oml.den * (el.den * (c.den * ql.den))) * (lam.den * (er.den * (c.den * qr.den))) : Nat) : Int))
             * ((((oml.den * el.den) * (lam.den * er.den))
                 * (c.den * (((lam.den * oml.den) * d2.den) * ((oml.den * ql.den) * (lam.den * qr.den)))) : Nat) : Int)
           = (((oml.num * el.num) * ((lam.den * er.den : Nat) : Int)
               + (lam.num * er.num) * ((oml.den * el.den : Nat) : Int))
              * ((c.den * (((lam.den * oml.den) * d2.den) * ((oml.den * ql.den) * (lam.den * qr.den))) : Nat) : Int)
              + (-(c.num * ((lam.num * oml.num * d2.num) * (((oml.den * ql.den) * (lam.den * qr.den) : Nat) : Int)
                            + ((oml.num * ql.num) * ((lam.den * qr.den : Nat) : Int)
                               + (lam.num * qr.num) * ((oml.den * ql.den : Nat) : Int))
                              * (((lam.den * oml.den) * d2.den : Nat) : Int))))
                * (((oml.den * el.den) * (lam.den * er.den) : Nat) : Int))
             * ((((oml.den * (el.den * (c.den * ql.den))) * (lam.den * (er.den * (c.den * qr.den))))
                 * ((c.den * (lam.den * oml.den)) * d2.den) : Nat) : Int)
      simp only [Int.natCast_mul]
      grind
    exact Q.le_of_eqv_right hident hcomb

/-- Core 1-line SOS identity powering Theorem 3 (Strict Infinitude of the Martingale Hierarchy):
    For ALL a, b, lam in [0, 1]:
      lam*(1 - lam)*(a + b)^2 <= (1 - lam)*a + lam*b.
    Proof identity:
      (1-lam)*a + lam*b - lam*(1-lam)*(a+b)^2 = (1-lam)*a*(1-a) + lam*b*(1-b) + ((1-lam)*a - lam*b)^2 >= 0! -/
theorem thm3_sos_identity (a b lam : Q)
    (ha0 : Q.zero ≤ a) (ha1 : a ≤ Q.one)
    (hb0 : Q.zero ≤ b) (hb1 : b ≤ Q.one)
    (hl0 : Q.zero ≤ lam) (hl1 : lam ≤ Q.one) :
    lam * (Q.one - lam) * Q.sq (a + b) ≤ (Q.one - lam) * a + lam * b := by
  have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr hl1
  have h1a : Q.zero ≤ Q.one - a := Q.sub_nonneg_iff.mpr ha1
  have h1b : Q.zero ≤ Q.one - b := Q.sub_nonneg_iff.mpr hb1
  have t1 : Q.zero ≤ (Q.one - lam) * a * (Q.one - a) := Q.mul_nonneg (Q.mul_nonneg homl ha0) h1a
  have t2 : Q.zero ≤ lam * b * (Q.one - b) := Q.mul_nonneg (Q.mul_nonneg hl0 hb0) h1b
  have t3 : Q.zero ≤ Q.sq ((Q.one - lam) * a - lam * b) := Q.sq_nonneg _
  have hsum_nn : Q.zero ≤ (Q.one - lam) * a * (Q.one - a) + lam * b * (Q.one - b) + Q.sq ((Q.one - lam) * a - lam * b) := by
    have h12 := Q.add_le_add t1 t2
    have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
    have h12' := Q.le_of_eqv_left hz h12
    exact Q.le_of_eqv_left hz (Q.add_le_add h12' t3)
  -- Check exact algebraic equivalence of the SOS sum with ((1-lam)*a + lam*b) - lam*(1-lam)*(a+b)^2
  have hdiff_eq : Q.eqv
      ((Q.one - lam) * a * (Q.one - a) + lam * b * (Q.one - b) + Q.sq ((Q.one - lam) * a - lam * b))
      (((Q.one - lam) * a + lam * b) - lam * (Q.one - lam) * Q.sq (a + b)) := by
    -- Convert to integers; oml.num / oml.den = (lam.den - lam.num) / lam.den
    unfold Q.eqv Q.sq Q.one
    change (((((1 * (lam.den : Int) + (-lam.num) * 1) * a.num * (1 * (a.den : Int) + (-a.num) * 1))
              * ((lam.den * b.den * (1 * b.den) : Nat) : Int)
              + (lam.num * b.num * (1 * (b.den : Int) + (-b.num) * 1))
              * (((1 * lam.den) * a.den * (1 * a.den) : Nat) : Int))
             * (((((1 * lam.den) * a.den) * (lam.den * b.den)) * (((1 * lam.den) * a.den) * (lam.den * b.den)) : Nat) : Int)
             + (((1 * (lam.den : Int) + (-lam.num) * 1) * a.num * ((lam.den * b.den : Nat) : Int)
                 + (-(lam.num * b.num)) * (((1 * lam.den) * a.den : Nat) : Int))
                * ((1 * (lam.den : Int) + (-lam.num) * 1) * a.num * ((lam.den * b.den : Nat) : Int)
                   + (-(lam.num * b.num)) * (((1 * lam.den) * a.den : Nat) : Int)))
               * (((((1 * lam.den) * a.den * (1 * a.den)) * (lam.den * b.den * (1 * b.den))) : Nat) : Int)))
            * (((((1 * lam.den) * a.den) * (lam.den * b.den))
                * ((lam.den * (1 * lam.den)) * ((a.den * b.den) * (a.den * b.den))) : Nat) : Int)
          = ((((1 * (lam.den : Int) + (-lam.num) * 1) * a.num * ((lam.den * b.den : Nat) : Int)
               + (lam.num * b.num) * (((1 * lam.den) * a.den : Nat) : Int))
              * (((lam.den * (1 * lam.den)) * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int)
              + (-(lam.num * (1 * (lam.den : Int) + (-lam.num) * 1)
                   * ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.num * (b.den : Int) + b.num * (a.den : Int)))))
                * ((((1 * lam.den) * a.den) * (lam.den * b.den) : Nat) : Int)))
            * (((((1 * lam.den) * a.den * (1 * a.den)) * (lam.den * b.den * (1 * b.den)))
                * ((((1 * lam.den) * a.den) * (lam.den * b.den)) * (((1 * lam.den) * a.den) * (lam.den * b.den))) : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
    grind
  exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right hdiff_eq hsum_nn)

/-- Theorem 3 (Quantitative Depth-m Survival Bound):
    For ANY depth m : Nat, ANY sequence of norm values satisfying s_root = (1-lam)*s_u + lam*s_v
    and d_uv <= s_u + s_v (which holds identically for both the nonnegative simplex in l_1
    and the hypercube face cone in l_inf!), every step of the strong-convexity hull operator
    decreases the slope by at most 1/2:
      (1-lam)*(c - k/2)*s_u + lam*(c - k/2)*s_v - (1/2)*lam*(1-lam)*d_uv^2
        >= (c - (k+1)/2) * ((1-lam)*s_u + lam*s_v). -/
theorem thm3_depth_induction_step (c k_half su sv duv lam : Q)
    (hsu0 : Q.zero ≤ su) (hsu1 : su ≤ Q.one)
    (hsv0 : Q.zero ≤ sv) (hsv1 : sv ≤ Q.one)
    (hl0 : Q.zero ≤ lam) (hl1 : lam ≤ Q.one)
    (hduv0 : Q.zero ≤ duv) (hduv : duv ≤ su + sv) :
    (c - (k_half + Q.mk' 1 2)) * ((Q.one - lam) * su + lam * sv)
      ≤ (Q.one - lam) * ((c - k_half) * su) + lam * ((c - k_half) * sv)
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq duv := by
  have hsos := thm3_sos_identity su sv lam hsu0 hsu1 hsv0 hsv1 hl0 hl1
  have hduv2 : Q.sq duv ≤ Q.sq (su + sv) := by
    unfold Q.sq
    have hnn := Q.add_le_add hsu0 hsv0
    have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hduv0 hduv)
                     (Q.mul_le_mul_of_nonneg_right hduv (Q.le_of_eqv_left hz hnn))
  have hcoeff_nn : Q.zero ≤ Q.mk' 1 2 * (lam * (Q.one - lam)) :=
    Q.mul_nonneg (by decide) (Q.mul_nonneg hl0 (Q.sub_nonneg_iff.mpr hl1))
  have hpen : Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq duv
            ≤ Q.mk' 1 2 * ((Q.one - lam) * su + lam * sv) := by
    have h1 := Q.mul_le_mul_of_nonneg_left hcoeff_nn hduv2
    have h2 := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 2 by decide) hsos
    have hassoc : Q.eqv (Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (su + sv))
                        (Q.mk' 1 2 * (lam * (Q.one - lam) * Q.sq (su + sv))) := by
      unfold Q.eqv
      change (1 * (lam.num * (Q.one - lam).num) * (Q.sq (su + sv)).num)
             * ((2 * ((lam.den * (Q.one - lam).den) * (Q.sq (su + sv)).den) : Nat) : Int)
           = (1 * (lam.num * (Q.one - lam).num * (Q.sq (su + sv)).num))
             * (((2 * (lam.den * (Q.one - lam).den)) * (Q.sq (su + sv)).den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact Q.le_trans (Q.le_of_eqv_right hassoc h1) h2
  -- Combine with algebraic identity:
  -- (1-l)*(c-k)*su + l*(c-k)*sv - (1/2)*((1-l)*su + l*sv) == (c - (k + 1/2))*((1-l)*su + l*sv)
  have hneg := Q.neg_le_neg hpen
  have hgoal1 := Q.add_le_add (Q.le_refl ((Q.one - lam) * ((c - k_half) * su) + lam * ((c - k_half) * sv))) hneg
  have hlin : Q.eqv
      ((c - (k_half + Q.mk' 1 2)) * ((Q.one - lam) * su + lam * sv))
      (((Q.one - lam) * ((c - k_half) * su) + lam * ((c - k_half) * sv))
       - Q.mk' 1 2 * ((Q.one - lam) * su + lam * sv)) := by
    let oml := Q.one - lam
    let s := oml * su + lam * sv
    unfold Q.eqv
    change ((c.num * ((k_half.den * 2 : Nat) : Int) + (-(k_half.num * 2 + 1 * (k_half.den : Int))) * (c.den : Int)) * s.num)
           * ((((oml.den * ((c.den * k_half.den) * su.den)) * (lam.den * ((c.den * k_half.den) * sv.den))) * (2 * s.den) : Nat) : Int)
         = ((((oml.num * ((c.num * (k_half.den : Int) + (-k_half.num) * (c.den : Int)) * su.num))
              * ((lam.den * ((c.den * k_half.den) * sv.den) : Nat) : Int)
              + (lam.num * ((c.num * (k_half.den : Int) + (-k_half.num) * (c.den : Int)) * sv.num))
              * ((oml.den * ((c.den * k_half.den) * su.den) : Nat) : Int))
             * ((2 * s.den : Nat) : Int)
             + (-(1 * s.num))
             * (((oml.den * ((c.den * k_half.den) * su.den)) * (lam.den * ((c.den * k_half.den) * sv.den)) : Nat) : Int)))
           * (((c.den * (k_half.den * 2)) * s.den : Nat) : Int)
    -- Expand s.num and s.den
    dsimp only [s]
    change ((c.num * ((k_half.den * 2 : Nat) : Int) + (-(k_half.num * 2 + 1 * (k_half.den : Int))) * (c.den : Int))
            * (oml.num * su.num * ((lam.den * sv.den : Nat) : Int) + lam.num * sv.num * ((oml.den * su.den : Nat) : Int)))
           * ((((oml.den * ((c.den * k_half.den) * su.den)) * (lam.den * ((c.den * k_half.den) * sv.den)))
               * (2 * ((oml.den * su.den) * (lam.den * sv.den))) : Nat) : Int)
         = ((((oml.num * ((c.num * (k_half.den : Int) + (-k_half.num) * (c.den : Int)) * su.num))
              * ((lam.den * ((c.den * k_half.den) * sv.den) : Nat) : Int)
              + (lam.num * ((c.num * (k_half.den : Int) + (-k_half.num) * (c.den : Int)) * sv.num))
              * ((oml.den * ((c.den * k_half.den) * su.den) : Nat) : Int))
             * ((2 * ((oml.den * su.den) * (lam.den * sv.den)) : Nat) : Int)
             + (-(1 * (oml.num * su.num * ((lam.den * sv.den : Nat) : Int) + lam.num * sv.num * ((oml.den * su.den : Nat) : Int))))
             * (((oml.den * ((c.den * k_half.den) * su.den)) * (lam.den * ((c.den * k_half.den) * sv.den)) : Nat) : Int)))
           * (((c.den * (k_half.den * 2)) * ((oml.den * su.den) * (lam.den * sv.den)) : Nat) : Int)
    simp only [Int.natCast_mul]
    grind
  exact Q.le_of_eqv_left hlin hgoal1

/-- Theorem 3 (Exact Depth-(m+1) Violation = 1/2 for EVERY m : Nat):
    On the complete balanced binary tree of depth (m + 1) where every sibling pair
    has dual distance 2 (realized by both the simplex {e_1,...,e_{2^{m+1}}} in l_1
    and the hypercube face {1} x {+-1}^{m+1} in l_inf!), each level subtracts (1/8)*2^2 = 1/2,
    so starting from leaf value c_m = (m + 1)/2 gives root upper bound 0 < 1/2 = root lower bound! -/
theorem thm3_depth_m_plus_1_exact_violation (m : Nat) :
    let c_m : Q := Q.mk' ((m + 1 : Nat) : Int) 2
    let total_drop : Q := Q.ofNat (m + 1) * (Q.mk' 1 8 * Q.sq (Q.ofNat 2))
    let root_ub : Q := c_m - total_drop
    let root_lb : Q := Q.mk' 1 2
    Q.eqv root_ub Q.zero ∧ Q.eqv (root_lb - root_ub) (Q.mk' 1 2) ∧ root_ub < root_lb := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Q.eqv Q.zero Q.sq Q.ofNat Q.mk'
    change ((((m + 1 : Nat) : Int) * ((1 * (8 * (1 * 1)) : Nat) : Int)
             + (-(((m + 1 : Nat) : Int) * (1 * (2 * 2)))) * 2) * 1)
         = 0 * ((2 * (1 * (8 * (1 * 1))) : Nat) : Int)
    omega
  · unfold Q.eqv Q.sq Q.ofNat Q.mk'
    change (1 * ((2 * (1 * (8 * (1 * 1))) : Nat) : Int)
            + (-((((m + 1 : Nat) : Int) * ((1 * (8 * (1 * 1)) : Nat) : Int)
                  + (-(((m + 1 : Nat) : Int) * (1 * (2 * 2)))) * 2))) * 2) * 2
         = 1 * ((2 * (2 * (1 * (8 * (1 * 1)))) : Nat) : Int)
    omega
  · unfold Q.sq Q.ofNat Q.mk'
    change ((((m + 1 : Nat) : Int) * ((1 * (8 * (1 * 1)) : Nat) : Int)
             + (-(((m + 1 : Nat) : Int) * (1 * (2 * 2)))) * 2) * 2)
         < 1 * ((2 * (1 * (8 * (1 * 1))) : Nat) : Int)
    omega

/-! ### End-to-End Arbitrary-Depth Strict Infinitude (C_m != C_{m+1} for ALL m : Nat) -/

private theorem q_mul_eqv_congr {a a' b b' : Q} (h1 : Q.eqv a a') (h2 : Q.eqv b b') :
    Q.eqv (a * b) (a' * b') := by
  unfold Q.eqv at h1 h2 ⊢
  change (a.num * b.num) * ((a'.den * b'.den : Nat) : Int)
       = (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]; grind

private theorem q_sub_eqv_congr {a a' b b' : Q} (h1 : Q.eqv a a') (h2 : Q.eqv b b') :
    Q.eqv (a - b) (a' - b') := by
  apply Q.add_eqv_congr h1
  unfold Q.eqv at h2 ⊢
  change (-b.num) * (b'.den : Int) = (-b'.num) * (b.den : Int)
  grind

private theorem q_sq_eqv_congr {a b : Q} (h : Q.eqv a b) : Q.eqv (Q.sq a) (Q.sq b) :=
  q_mul_eqv_congr h h

private theorem q_max_eqv_congr {a a' b b' : Q} (h1 : Q.eqv a a') (h2 : Q.eqv b b') :
    Q.eqv (Q.max a b) (Q.max a' b') := by
  apply Q.eqv_of_le_antisymm
  · apply Q.max_le
    · exact Q.le_of_eqv_left h1 (Q.le_max_left a' b')
    · exact Q.le_of_eqv_left h2 (Q.le_max_right a' b')
  · apply Q.max_le
    · exact Q.le_of_eqv_left (Q.eqv_symm h1) (Q.le_max_left a b)
    · exact Q.le_of_eqv_left (Q.eqv_symm h2) (Q.le_max_right a b)

private theorem q_mix_const (lam c : Q) : Q.eqv ((Q.one - lam) * c + lam * c) c := by
  unfold Q.eqv Q.one
  change (((1 * (lam.den : Int) + (-lam.num) * 1) * c.num) * ((lam.den * c.den : Nat) : Int)
          + (lam.num * c.num) * (((1 * lam.den) * c.den : Nat) : Int)) * (c.den : Int)
       = c.num * ((((1 * lam.den) * c.den) * (lam.den * c.den) : Nat) : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
  grind

private theorem q_half_step_rearrange (lam el er ql qr d2 : Q) :
    Q.eqv
      (((Q.one - lam) * (el - Q.mk' 1 2 * ql) + lam * (er - Q.mk' 1 2 * qr))
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * d2)
      (((Q.one - lam) * el + lam * er)
        - Q.mk' 1 2 * (lam * (Q.one - lam) * d2 + ((Q.one - lam) * ql + lam * qr))) := by
  let oml := Q.one - lam
  let c : Q := Q.mk' 1 2
  unfold Q.eqv
  change (((oml.num * (el.num * ((c.den * ql.den : Nat) : Int) + (-(c.num * ql.num)) * (el.den : Int)))
            * ((lam.den * (er.den * (c.den * qr.den)) : Nat) : Int)
           + (lam.num * (er.num * ((c.den * qr.den : Nat) : Int) + (-(c.num * qr.num)) * (er.den : Int)))
            * ((oml.den * (el.den * (c.den * ql.den)) : Nat) : Int))
          * (((c.den * (lam.den * oml.den)) * d2.den : Nat) : Int)
          + (-(c.num * (lam.num * oml.num) * d2.num))
            * (((oml.den * (el.den * (c.den * ql.den))) * (lam.den * (er.den * (c.den * qr.den))) : Nat) : Int))
         * ((((oml.den * el.den) * (lam.den * er.den))
             * (c.den * (((lam.den * oml.den) * d2.den) * ((oml.den * ql.den) * (lam.den * qr.den)))) : Nat) : Int)
       = (((oml.num * el.num) * ((lam.den * er.den : Nat) : Int)
           + (lam.num * er.num) * ((oml.den * el.den : Nat) : Int))
          * ((c.den * (((lam.den * oml.den) * d2.den) * ((oml.den * ql.den) * (lam.den * qr.den))) : Nat) : Int)
          + (-(c.num * ((lam.num * oml.num * d2.num) * (((oml.den * ql.den) * (lam.den * qr.den) : Nat) : Int)
                        + ((oml.num * ql.num) * ((lam.den * qr.den : Nat) : Int)
                           + (lam.num * qr.num) * ((oml.den * ql.den : Nat) : Int))
                          * (((lam.den * oml.den) * d2.den : Nat) : Int))))
            * (((oml.den * el.den) * (lam.den * er.den) : Nat) : Int))
         * ((((oml.den * (el.den * (c.den * ql.den))) * (lam.den * (er.den * (c.den * qr.den))))
             * ((c.den * (lam.den * oml.den)) * d2.den) : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

/-- THEOREM 3 (Universal Depth-m Martingale Survival for ALL m : Nat and ALL depth <= m trees):
    For EVERY normed space (E, mix, dist), EVERY linear functional s : E -> [0, 1] with
    dist u v <= s u + s v, EVERY depth m : Nat, and EVERY finite binary martingale tree T of
    depth <= m whose leaves satisfy h0(g) >= ((m + 1)/2) * s(g),
      expectedVal h0 T - (1/2) * expectedQuadVar T >= ((m + 1 - depth T)/2) * s(root T) >= (1/2) * s(root T). -/
theorem thm3_depth_m_tree_survival
    {E : Type} (mix : Q → E → E → E) (dist : E → E → Q)
    (s h0 : E → Q) (m : Nat)
    (hs_lin : ∀ (lam : Q) (u v : E), Q.zero ≤ lam → lam ≤ Q.one →
      Q.eqv (s (mix lam u v)) ((Q.one - lam) * s u + lam * s v))
    (hs_bounds : ∀ x : E, Q.zero ≤ s x ∧ s x ≤ Q.one)
    (hdist : ∀ u v : E, Q.zero ≤ dist u v ∧ dist u v ≤ s u + s v)
    (hleaf : ∀ g : E, Q.mk' ((m + 1 : Nat) : Int) 2 * s g ≤ h0 g)
    (T : MartingaleTree E) (hdepth : T.depth ≤ m) :
    Q.mk' ((m + 1 - T.depth : Nat) : Int) 2 * s (MartingaleTree.root mix T)
      ≤ MartingaleTree.expectedVal h0 T
        - Q.mk' 1 2 * MartingaleTree.expectedQuadVar mix dist T := by
  induction T with
  | leaf g =>
    unfold MartingaleTree.depth MartingaleTree.root MartingaleTree.expectedVal MartingaleTree.expectedQuadVar
    simp only [Nat.sub_zero]
    have hzero : Q.eqv (h0 g) (h0 g - Q.mk' 1 2 * Q.zero) := by
      unfold Q.eqv Q.zero Q.mk'
      change (h0 g).num * (((h0 g).den * (2 * 1) : Nat) : Int)
           = ((h0 g).num * ((2 * 1 : Nat) : Int) + (-(1 * 0)) * ((h0 g).den : Int)) * ((h0 g).den : Int)
      simp only [Int.natCast_mul]; grind
    exact Q.le_of_eqv_right hzero (hleaf g)
  | split lam h0l h1l l r ihl ihr =>
    unfold MartingaleTree.depth at hdepth ⊢
    unfold MartingaleTree.root MartingaleTree.expectedVal MartingaleTree.expectedQuadVar
    let d := Nat.max l.depth r.depth
    have hld : l.depth ≤ d := Nat.le_max_left l.depth r.depth
    have hrd : r.depth ≤ d := Nat.le_max_right l.depth r.depth
    have hlm : l.depth ≤ m := by omega
    have hrm : r.depth ≤ m := by omega
    have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr h1l
    let c : Q := Q.mk' ((m + 1 : Nat) : Int) 2
    let khalf : Q := Q.mk' (d : Int) 2
    have hcd_le_l : c - khalf ≤ Q.mk' ((m + 1 - l.depth : Nat) : Int) 2 := by
      unfold c khalf Q.mk'
      change (((m + 1 : Nat) : Int) * 2 + (-(d : Int)) * 2) * 2
           ≤ ((m + 1 - l.depth : Nat) : Int) * ((2 * 2 : Nat) : Int)
      omega
    have hcd_le_r : c - khalf ≤ Q.mk' ((m + 1 - r.depth : Nat) : Int) 2 := by
      unfold c khalf Q.mk'
      change (((m + 1 : Nat) : Int) * 2 + (-(d : Int)) * 2) * 2
           ≤ ((m + 1 - r.depth : Nat) : Int) * ((2 * 2 : Nat) : Int)
      omega
    have hl' : (c - khalf) * s (MartingaleTree.root mix l)
        ≤ MartingaleTree.expectedVal h0 l - Q.mk' 1 2 * MartingaleTree.expectedQuadVar mix dist l :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hcd_le_l (hs_bounds _).1) (ihl hlm)
    have hr' : (c - khalf) * s (MartingaleTree.root mix r)
        ≤ MartingaleTree.expectedVal h0 r - Q.mk' 1 2 * MartingaleTree.expectedQuadVar mix dist r :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hcd_le_r (hs_bounds _).1) (ihr hrm)
    have hstep := thm3_depth_induction_step c khalf
      (s (MartingaleTree.root mix l)) (s (MartingaleTree.root mix r))
      (dist (MartingaleTree.root mix l) (MartingaleTree.root mix r)) lam
      (hs_bounds _).1 (hs_bounds _).2 (hs_bounds _).1 (hs_bounds _).2 h0l h1l
      (hdist _ _).1 (hdist _ _).2
    have hcomb1 :
        (Q.one - lam) * ((c - khalf) * s (MartingaleTree.root mix l))
          + lam * ((c - khalf) * s (MartingaleTree.root mix r))
          - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (dist (MartingaleTree.root mix l) (MartingaleTree.root mix r))
        ≤ ((Q.one - lam) * (MartingaleTree.expectedVal h0 l - Q.mk' 1 2 * MartingaleTree.expectedQuadVar mix dist l)
          + lam * (MartingaleTree.expectedVal h0 r - Q.mk' 1 2 * MartingaleTree.expectedQuadVar mix dist r))
          - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (dist (MartingaleTree.root mix l) (MartingaleTree.root mix r)) :=
      Q.add_le_add
        (Q.add_le_add (Q.mul_le_mul_of_nonneg_left homl hl') (Q.mul_le_mul_of_nonneg_left h0l hr'))
        (Q.le_refl _)
    have hcomb2 := Q.le_of_eqv_right
      (q_half_step_rearrange lam
        (MartingaleTree.expectedVal h0 l) (MartingaleTree.expectedVal h0 r)
        (MartingaleTree.expectedQuadVar mix dist l) (MartingaleTree.expectedQuadVar mix dist r)
        (Q.sq (dist (MartingaleTree.root mix l) (MartingaleTree.root mix r))))
      (Q.le_trans hstep hcomb1)
    have hcoeff_eq : Q.eqv (Q.mk' ((m + 1 - (1 + d) : Nat) : Int) 2) (c - (khalf + Q.mk' 1 2)) := by
      unfold Q.eqv c khalf Q.mk'
      change ((m + 1 - (1 + d) : Nat) : Int) * ((2 * (2 * 2) : Nat) : Int)
           = (((m + 1 : Nat) : Int) * ((2 * 2 : Nat) : Int) + (-((d : Int) * 2 + 1 * 2)) * 2) * 2
      omega
    have hlhs_eq : Q.eqv
        (Q.mk' ((m + 1 - (1 + d) : Nat) : Int) 2 * s (mix lam (MartingaleTree.root mix l) (MartingaleTree.root mix r)))
        ((c - (khalf + Q.mk' 1 2)) * ((Q.one - lam) * s (MartingaleTree.root mix l) + lam * s (MartingaleTree.root mix r))) :=
      q_mul_eqv_congr hcoeff_eq (hs_lin lam _ _ h0l h1l)
    exact Q.le_of_eqv_left hlhs_eq hcomb2

/-- Arbitrary-dimension list vector operations for the explicit hypercube-face martingale family. -/
def listMix (lam : Q) : List Q → List Q → List Q
  | a :: as, b :: bs => ((Q.one - lam) * a + lam * b) :: listMix lam as bs
  | _, _ => []

def listSub : List Q → List Q → List Q
  | a :: as, b :: bs => (a - b) :: listSub as bs
  | _, _ => []

def listLinf : List Q → Q
  | [] => Q.zero
  | x :: xs => Q.max (Q.abs x) (listLinf xs)

def listLinfDist (u v : List Q) : Q := listLinf (listSub u v)

def listEqv : List Q → List Q → Prop
  | [], [] => True
  | a :: as, b :: bs => Q.eqv a b ∧ listEqv as bs
  | _, _ => False

def zeros : Nat → List Q
  | 0 => []
  | k + 1 => Q.zero :: zeros k

def MartingaleTree.map {E F : Type} (f : E → F) : MartingaleTree E → MartingaleTree F
  | leaf g => leaf (f g)
  | split lam h0 h1 l r => split lam h0 h1 (map f l) (map f r)

def MartingaleTree.allLeaves {E : Type} (P : E → Prop) : MartingaleTree E → Prop
  | leaf g => P g
  | split _ _ _ l r => allLeaves P l ∧ allLeaves P r

/-- Complete balanced binary martingale of depth k on the sign hypercube {+-1}^k in Q^k. -/
def signTree : Nat → MartingaleTree (List Q)
  | 0 => MartingaleTree.leaf []
  | k + 1 =>
      MartingaleTree.split (Q.mk' 1 2) (by decide) (by decide)
        (MartingaleTree.map (fun v => Q.one :: v) (signTree k))
        (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k))

/-- Explicit 2^{m+1}-leaf binary martingale of depth (m + 1) on the hypercube face
    {1} x {+-1}^{m+1} in Q^{m+2} (dual space of (R^{m+2}, l_1)). -/
def hypercubeFaceTree (m : Nat) : MartingaleTree (List Q) :=
  MartingaleTree.map (fun v => Q.one :: v) (signTree (m + 1))

private theorem listEqv_refl (xs : List Q) : listEqv xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨Q.eqv_refl x, ih⟩

private theorem listEqv_trans {xs ys zs : List Q} (h1 : listEqv xs ys) (h2 : listEqv ys zs) :
    listEqv xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with
      | nil => trivial
      | cons _ _ => exact False.elim h2
    | cons _ _ => exact False.elim h1
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h1
    | cons y ys =>
      cases zs with
      | nil => exact False.elim h2
      | cons z zs => exact ⟨Q.eqv_trans h1.1 h2.1, ih h1.2 h2.2⟩

private theorem listMix_eqv_congr {lam : Q} {xs xs' ys ys' : List Q}
    (hx : listEqv xs xs') (hy : listEqv ys ys') :
    listEqv (listMix lam xs ys) (listMix lam xs' ys') := by
  induction xs generalizing xs' ys ys' with
  | nil =>
    cases xs' with
    | nil => trivial
    | cons _ _ => exact False.elim hx
  | cons x xs ih =>
    cases xs' with
    | nil => exact False.elim hx
    | cons x' xs' =>
      cases ys with
      | nil =>
        cases ys' with
        | nil => trivial
        | cons _ _ => exact False.elim hy
      | cons y ys =>
        cases ys' with
        | nil => exact False.elim hy
        | cons y' ys' =>
          exact ⟨Q.add_eqv_congr (q_mul_eqv_congr (Q.eqv_refl _) hx.1)
                                 (q_mul_eqv_congr (Q.eqv_refl _) hy.1),
                 ih hx.2 hy.2⟩

private theorem listSub_eqv_congr {xs xs' ys ys' : List Q}
    (hx : listEqv xs xs') (hy : listEqv ys ys') :
    listEqv (listSub xs ys) (listSub xs' ys') := by
  induction xs generalizing xs' ys ys' with
  | nil =>
    cases xs' with
    | nil => trivial
    | cons _ _ => exact False.elim hx
  | cons x xs ih =>
    cases xs' with
    | nil => exact False.elim hx
    | cons x' xs' =>
      cases ys with
      | nil =>
        cases ys' with
        | nil => trivial
        | cons _ _ => exact False.elim hy
      | cons y ys =>
        cases ys' with
        | nil => exact False.elim hy
        | cons y' ys' =>
          exact ⟨q_sub_eqv_congr hx.1 hy.1, ih hx.2 hy.2⟩

private theorem listLinf_nonneg (xs : List Q) : Q.zero ≤ listLinf xs := by
  induction xs with
  | nil => exact Q.le_refl _
  | cons x xs ih => exact Q.le_trans ih (Q.le_max_right _ _)

private theorem listLinf_eqv_congr {xs ys : List Q} (h : listEqv xs ys) :
    Q.eqv (listLinf xs) (listLinf ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Q.eqv_refl _
    | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys => exact q_max_eqv_congr (Q.abs_eqv_congr h.1) (ih h.2)

private theorem listLinf_zeros (k : Nat) : Q.eqv (listLinf (zeros k)) Q.zero := by
  induction k with
  | zero => exact Q.eqv_refl _
  | succ k ih =>
    unfold zeros listLinf
    have hm : Q.eqv (Q.max (Q.abs Q.zero) (listLinf (zeros k))) (Q.max Q.zero Q.zero) :=
      q_max_eqv_congr (by decide) ih
    exact Q.eqv_trans hm (by decide)

private theorem listLinf_cons_zero_sub (c : Q) (u v : List Q) :
    Q.eqv (listLinfDist (c :: u) (c :: v)) (listLinfDist u v) := by
  change Q.eqv (Q.max (Q.abs (c - c)) (listLinf (listSub u v))) (listLinf (listSub u v))
  have hcc : Q.eqv (c - c) Q.zero := by
    unfold Q.eqv Q.zero
    change (c.num * (c.den : Int) + (-c.num) * (c.den : Int)) * 1 = 0 * ((c.den * c.den : Nat) : Int)
    grind
  have habs : Q.eqv (Q.abs (c - c)) Q.zero :=
    Q.eqv_trans (Q.abs_eqv_congr hcc) (by decide)
  apply Q.eqv_of_le_antisymm
  · exact Q.max_le (Q.le_of_eqv_left habs (listLinf_nonneg (listSub u v))) (Q.le_refl _)
  · exact Q.le_max_right _ _

private theorem root_map_cons (c : Q) (T : MartingaleTree (List Q)) :
    listEqv (MartingaleTree.root listMix (MartingaleTree.map (fun v => c :: v) T))
            (c :: MartingaleTree.root listMix T) := by
  induction T with
  | leaf g => exact listEqv_refl (c :: g)
  | split lam _ _ l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.root
    have hm := listMix_eqv_congr (lam := lam) ihl ihr
    exact listEqv_trans hm ⟨q_mix_const lam c, listEqv_refl _⟩

private theorem expectedQuadVar_map_cons (c : Q) (T : MartingaleTree (List Q)) :
    Q.eqv (MartingaleTree.expectedQuadVar listMix listLinfDist (MartingaleTree.map (fun v => c :: v) T))
          (MartingaleTree.expectedQuadVar listMix listLinfDist T) := by
  induction T with
  | leaf _ => exact Q.eqv_refl _
  | split lam _ _ l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.expectedQuadVar
    have hd1 : Q.eqv (listLinfDist
        (MartingaleTree.root listMix (MartingaleTree.map (fun v => c :: v) l))
        (MartingaleTree.root listMix (MartingaleTree.map (fun v => c :: v) r)))
        (listLinfDist (c :: MartingaleTree.root listMix l) (c :: MartingaleTree.root listMix r)) :=
      listLinf_eqv_congr (listSub_eqv_congr (root_map_cons c l) (root_map_cons c r))
    have hd := Q.eqv_trans hd1 (listLinf_cons_zero_sub c _ _)
    exact Q.add_eqv_congr
      (q_mul_eqv_congr (Q.eqv_refl _) (q_sq_eqv_congr hd))
      (Q.add_eqv_congr (q_mul_eqv_congr (Q.eqv_refl _) ihl) (q_mul_eqv_congr (Q.eqv_refl _) ihr))

private theorem listMix_zeros (lam : Q) (k : Nat) :
    listEqv (listMix lam (zeros k) (zeros k)) (zeros k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨q_mix_const lam Q.zero, ih⟩

private theorem root_signTree_zeros (k : Nat) :
    listEqv (MartingaleTree.root listMix (signTree k)) (zeros k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    unfold signTree MartingaleTree.root
    have hl : listEqv (MartingaleTree.root listMix (MartingaleTree.map (fun v => Q.one :: v) (signTree k)))
                      (Q.one :: zeros k) :=
      listEqv_trans (root_map_cons Q.one (signTree k)) ⟨Q.eqv_refl _, ih⟩
    have hr : listEqv (MartingaleTree.root listMix (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k)))
                      ((-Q.one) :: zeros k) :=
      listEqv_trans (root_map_cons (-Q.one) (signTree k)) ⟨Q.eqv_refl _, ih⟩
    have hm := listMix_eqv_congr (lam := Q.mk' 1 2) hl hr
    exact listEqv_trans hm ⟨by decide, listMix_zeros (Q.mk' 1 2) k⟩

private theorem expectedQuadVar_signTree (k : Nat) :
    Q.eqv (MartingaleTree.expectedQuadVar listMix listLinfDist (signTree k)) (Q.ofNat k) := by
  induction k with
  | zero => exact Q.eqv_refl _
  | succ k ih =>
    unfold signTree MartingaleTree.expectedQuadVar
    have hl : listEqv (MartingaleTree.root listMix (MartingaleTree.map (fun v => Q.one :: v) (signTree k)))
                      (Q.one :: zeros k) :=
      listEqv_trans (root_map_cons Q.one (signTree k)) ⟨Q.eqv_refl _, root_signTree_zeros k⟩
    have hr : listEqv (MartingaleTree.root listMix (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k)))
                      ((-Q.one) :: zeros k) :=
      listEqv_trans (root_map_cons (-Q.one) (signTree k)) ⟨Q.eqv_refl _, root_signTree_zeros k⟩
    have hsub : listEqv
        (listSub (MartingaleTree.root listMix (MartingaleTree.map (fun v => Q.one :: v) (signTree k)))
                 (MartingaleTree.root listMix (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k))))
        ((Q.one - (-Q.one)) :: listSub (zeros k) (zeros k)) :=
      listSub_eqv_congr hl hr
    have hsubz : ∀ n, listEqv (listSub (zeros n) (zeros n)) (zeros n) := by
      intro n; induction n with
      | zero => trivial
      | succ n ihn => exact ⟨by decide, ihn⟩
    have hdist2 : Q.eqv
        (listLinfDist (MartingaleTree.root listMix (MartingaleTree.map (fun v => Q.one :: v) (signTree k)))
                      (MartingaleTree.root listMix (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k))))
        (Q.ofNat 2) := by
      have hsub' : listEqv ((Q.one - (-Q.one)) :: listSub (zeros k) (zeros k))
                           ((Q.one - (-Q.one)) :: zeros k) :=
        ⟨Q.eqv_refl _, hsubz k⟩
      have h1 := listLinf_eqv_congr (listEqv_trans hsub hsub')
      have h2 : Q.eqv (listLinf ((Q.one - (-Q.one)) :: zeros k)) (Q.max (Q.ofNat 2) Q.zero) :=
        q_max_eqv_congr (by decide) (listLinf_zeros k)
      exact Q.eqv_trans h1 (Q.eqv_trans h2 (by decide))
    have htop : Q.eqv
        (Q.mk' 1 2 * (Q.one - Q.mk' 1 2)
          * Q.sq (listLinfDist
              (MartingaleTree.root listMix (MartingaleTree.map (fun v => Q.one :: v) (signTree k)))
              (MartingaleTree.root listMix (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k)))))
        Q.one :=
      Q.eqv_trans (q_mul_eqv_congr (Q.eqv_refl _) (q_sq_eqv_congr hdist2)) (by decide)
    have hql := Q.eqv_trans (expectedQuadVar_map_cons Q.one (signTree k)) ih
    have hqr := Q.eqv_trans (expectedQuadVar_map_cons (-Q.one) (signTree k)) ih
    have hsubq : Q.eqv
        ((Q.one - Q.mk' 1 2) * MartingaleTree.expectedQuadVar listMix listLinfDist (MartingaleTree.map (fun v => Q.one :: v) (signTree k))
          + Q.mk' 1 2 * MartingaleTree.expectedQuadVar listMix listLinfDist (MartingaleTree.map (fun v => (-Q.one) :: v) (signTree k)))
        (Q.ofNat k) :=
      Q.eqv_trans
        (Q.add_eqv_congr (q_mul_eqv_congr (Q.eqv_refl _) hql) (q_mul_eqv_congr (Q.eqv_refl _) hqr))
        (q_mix_const (Q.mk' 1 2) (Q.ofNat k))
    have hsum := Q.add_eqv_congr htop hsubq
    have hsucc : Q.eqv (Q.one + Q.ofNat k) (Q.ofNat (k + 1)) := by
      unfold Q.eqv Q.one Q.ofNat
      change (1 * 1 + (k : Int) * 1) * 1 = ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      omega
    exact Q.eqv_trans hsum hsucc

private theorem depth_map {E F : Type} (f : E → F) (T : MartingaleTree E) :
    (MartingaleTree.map f T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | split _ _ _ l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.depth; rw [ihl, ihr]

private theorem depth_signTree (k : Nat) : (signTree k).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold signTree MartingaleTree.depth
    rw [depth_map, depth_map, ih]; simp only [Nat.max_def]; split <;> omega

private theorem allLeaves_map {E F : Type} (f : E → F) (P : F → Prop) (T : MartingaleTree E) :
    MartingaleTree.allLeaves P (MartingaleTree.map f T) ↔ MartingaleTree.allLeaves (fun g => P (f g)) T := by
  induction T with
  | leaf _ => exact Iff.rfl
  | split _ _ _ l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.allLeaves
    exact ⟨fun ⟨hl, hr⟩ => ⟨ihl.mp hl, ihr.mp hr⟩, fun ⟨hl, hr⟩ => ⟨ihl.mpr hl, ihr.mpr hr⟩⟩

private theorem signTree_leaves_spec (k : Nat) :
    MartingaleTree.allLeaves (fun v => v.length = k ∧ ∀ x ∈ v, x = Q.one ∨ x = -Q.one) (signTree k) := by
  induction k with
  | zero =>
    unfold signTree MartingaleTree.allLeaves
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ k ih =>
    unfold signTree MartingaleTree.allLeaves
    rw [allLeaves_map, allLeaves_map]
    have hmono : ∀ (P Qp : List Q → Prop) (T : MartingaleTree (List Q)),
        (∀ v, P v → Qp v) → MartingaleTree.allLeaves P T → MartingaleTree.allLeaves Qp T := by
      intro P Qp T hPQ hT
      induction T with
      | leaf g => exact hPQ g hT
      | split _ _ _ l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
    refine ⟨hmono _ _ _ (fun v hv => ?_) ih, hmono _ _ _ (fun v hv => ?_) ih⟩
    · refine ⟨by simp [hv.1], fun x hx => ?_⟩
      cases hx with
      | head => exact Or.inl rfl
      | tail _ hxt => exact hv.2 x hxt
    · refine ⟨by simp [hv.1], fun x hx => ?_⟩
      cases hx with
      | head => exact Or.inr rfl
      | tail _ hxt => exact hv.2 x hxt

private theorem expectedVal_le_const {E : Type} (phi : E → Q) (c : Q) (T : MartingaleTree E)
    (h : MartingaleTree.allLeaves (fun g => phi g ≤ c) T) :
    MartingaleTree.expectedVal phi T ≤ c := by
  induction T with
  | leaf g => exact h
  | split lam h0l h1l l r ihl ihr =>
    unfold MartingaleTree.expectedVal
    have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr h1l
    have hsum := Q.add_le_add
      (Q.mul_le_mul_of_nonneg_left homl (ihl h.1))
      (Q.mul_le_mul_of_nonneg_left h0l (ihr h.2))
    exact Q.le_of_eqv_right (q_mix_const lam c) hsum

/-- Structural specification of `hypercubeFaceTree m`:
    exact depth `m + 1`, and EVERY leaf is a genuine vertex `(1, s_1, ..., s_{m+1}) ∈ {1} × {±1}^{m+1}`
    in `Q^{m+2}`. -/
theorem thm3_hypercube_tree_spec (m : Nat) :
    (hypercubeFaceTree m).depth = m + 1
    ∧ MartingaleTree.allLeaves
        (fun v => v.length = m + 2 ∧ v.head? = some Q.one ∧ ∀ x ∈ v.tail, x = Q.one ∨ x = -Q.one)
        (hypercubeFaceTree m) := by
  refine ⟨?_, ?_⟩
  · unfold hypercubeFaceTree; rw [depth_map, depth_signTree]
  · unfold hypercubeFaceTree
    rw [allLeaves_map]
    have hmono : ∀ (P Qp : List Q → Prop) (T : MartingaleTree (List Q)),
        (∀ v, P v → Qp v) → MartingaleTree.allLeaves P T → MartingaleTree.allLeaves Qp T := by
      intro P Qp T hPQ hT
      induction T with
      | leaf g => exact hPQ g hT
      | split _ _ _ l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
    exact hmono _ _ _ (fun v hv => ⟨by simp [hv.1], rfl, hv.2⟩) (signTree_leaves_spec (m + 1))

/-- THEOREM 3 (Universal End-to-End Depth-(m+1) Impossibility on the Hypercube Face for ALL m : Nat):
    For EVERY m : Nat, NO 1-strongly convex function phi : List Q -> Q with respect to the
    l_inf dual norm satisfying phi(g) >= (1/2) ||g||_inf^2 and phi(v) <= (m+1)/2 on all 2^{m+1}
    hypercube-face vertices of `hypercubeFaceTree m` can exist! -/
theorem thm3_hypercube_depth_m_plus_1_impossible (m : Nat)
    (phi : List Q → Q)
    (hsc : IsStronglyConvex listMix listLinfDist Q.one phi)
    (h0_lb : ∀ g : List Q, Q.mk' 1 2 * Q.sq (listLinf g) ≤ phi g)
    (hleaves : MartingaleTree.allLeaves (fun g => phi g ≤ Q.mk' ((m + 1 : Nat) : Int) 2) (hypercubeFaceTree m)) :
    False := by
  have htree := thm2_martingale_tree_soundness listMix listLinfDist Q.one phi hsc (hypercubeFaceTree m)
  have hlb := h0_lb (MartingaleTree.root listMix (hypercubeFaceTree m))
  have hroot : listEqv (MartingaleTree.root listMix (hypercubeFaceTree m)) (Q.one :: zeros (m + 1)) :=
    listEqv_trans (root_map_cons Q.one (signTree (m + 1))) ⟨Q.eqv_refl _, root_signTree_zeros (m + 1)⟩
  have hnorm1 : Q.eqv (listLinf (MartingaleTree.root listMix (hypercubeFaceTree m))) Q.one := by
    have h1 := listLinf_eqv_congr hroot
    have h2 : Q.eqv (listLinf (Q.one :: zeros (m + 1))) (Q.max Q.one Q.zero) :=
      q_max_eqv_congr (by decide) (listLinf_zeros (m + 1))
    exact Q.eqv_trans h1 (Q.eqv_trans h2 (by decide))
  have hlb_half : Q.mk' 1 2 ≤ phi (MartingaleTree.root listMix (hypercubeFaceTree m)) := by
    have heq : Q.eqv (Q.mk' 1 2) (Q.mk' 1 2 * Q.sq (listLinf (MartingaleTree.root listMix (hypercubeFaceTree m)))) :=
      Q.eqv_trans (by decide) (q_mul_eqv_congr (Q.eqv_refl _) (q_sq_eqv_congr (Q.eqv_symm hnorm1)))
    exact Q.le_of_eqv_left heq hlb
  have hval : MartingaleTree.expectedVal phi (hypercubeFaceTree m) ≤ Q.mk' ((m + 1 : Nat) : Int) 2 :=
    expectedVal_le_const phi _ _ hleaves
  have hqv : Q.eqv (MartingaleTree.expectedQuadVar listMix listLinfDist (hypercubeFaceTree m)) (Q.ofNat (m + 1)) :=
    Q.eqv_trans (expectedQuadVar_map_cons Q.one (signTree (m + 1))) (expectedQuadVar_signTree (m + 1))
  have hub_eq : Q.eqv
      (Q.mk' ((m + 1 : Nat) : Int) 2 - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar listMix listLinfDist (hypercubeFaceTree m))
      Q.zero := by
    have h1 : Q.eqv
        (Q.mk' ((m + 1 : Nat) : Int) 2 - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar listMix listLinfDist (hypercubeFaceTree m))
        (Q.mk' ((m + 1 : Nat) : Int) 2 - Q.mk' 1 2 * Q.one * Q.ofNat (m + 1)) :=
      q_sub_eqv_congr (Q.eqv_refl _) (q_mul_eqv_congr (Q.eqv_refl _) hqv)
    have h2 : Q.eqv (Q.mk' ((m + 1 : Nat) : Int) 2 - Q.mk' 1 2 * Q.one * Q.ofNat (m + 1)) Q.zero := by
      unfold Q.eqv Q.zero Q.one Q.ofNat Q.mk'
      change (((m + 1 : Nat) : Int) * (((2 * 1) * 1 : Nat) : Int) + (-(1 * 1 * ((m + 1 : Nat) : Int))) * 2) * 1
           = 0 * ((2 * ((2 * 1) * 1) : Nat) : Int)
      omega
    exact Q.eqv_trans h1 h2
  have hub : phi (MartingaleTree.root listMix (hypercubeFaceTree m)) ≤ Q.zero :=
    Q.le_of_eqv_right hub_eq (Q.le_trans htree (Q.add_le_add hval (Q.le_refl _)))
  exact Q.not_lt_of_le (Q.le_trans hlb_half hub) (by decide)

/-! ### Concrete Non-Vacuous Instantiation of Depth-m Survival on the Hypercube-Face Cone -/

private theorem q_zero_add_zero : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
private theorem q_zero_le_half : Q.zero ≤ Q.mk' 1 2 := by decide
private theorem q_zero_le_one : Q.zero ≤ Q.one := by decide

private theorem q_abs_nonneg_eqv {x : Q} (hx : Q.zero ≤ x) : Q.eqv (Q.abs x) x := by
  have hxn : 0 ≤ x.num := by change 0 * (x.den : Int) ≤ x.num * 1 at hx; omega
  unfold Q.eqv Q.abs
  change (x.num.natAbs : Int) * (x.den : Int) = x.num * (x.den : Int)
  have he : (x.num.natAbs : Int) = x.num := by omega
  rw [he]

private theorem q_abs_neg_eqv (x : Q) : Q.eqv (Q.abs (-x)) (Q.abs x) := by
  unfold Q.eqv Q.abs
  change ((-x.num).natAbs : Int) * (x.den : Int) = (x.num.natAbs : Int) * (x.den : Int)
  rw [Int.natAbs_neg]

private theorem q_abs_mul_nonneg_left {c x : Q} (hc : Q.zero ≤ c) :
    Q.eqv (Q.abs (c * x)) (c * Q.abs x) := by
  have hcn : 0 ≤ c.num := by change 0 * (c.den : Int) ≤ c.num * 1 at hc; omega
  unfold Q.eqv Q.abs
  change ((c.num * x.num).natAbs : Int) * ((c.den * x.den : Nat) : Int)
       = (c.num * (x.num.natAbs : Int)) * ((c.den * x.den : Nat) : Int)
  rw [Int.natAbs_mul, Int.natCast_mul]
  have he : (c.num.natAbs : Int) = c.num := by omega
  rw [he]

private theorem listMix_length (lam : Q) (u v : List Q) (h : u.length = v.length) :
    (listMix lam u v).length = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      unfold listMix
      simp only [List.length_cons, ih ys h]

private theorem listLinf_mix_le (lam : Q) (h0 : Q.zero ≤ lam) (h1 : lam ≤ Q.one)
    (u v : List Q) (a b : Q) (ha : Q.zero ≤ a) (hb : Q.zero ≤ b)
    (hu : listLinf u ≤ a) (hv : listLinf v ≤ b) :
    listLinf (listMix lam u v) ≤ (Q.one - lam) * a + lam * b := by
  have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr h1
  have hrhs_nn : Q.zero ≤ (Q.one - lam) * a + lam * b :=
    Q.le_of_eqv_left q_zero_add_zero
      (Q.add_le_add (Q.mul_nonneg homl ha) (Q.mul_nonneg h0 hb))
  induction u generalizing v with
  | nil => exact hrhs_nn
  | cons x xs ih =>
    cases v with
    | nil => exact hrhs_nn
    | cons y ys =>
      unfold listMix listLinf
      apply Q.max_le
      · have hx : Q.abs x ≤ a := Q.le_trans (Q.le_max_left _ _) hu
        have hy : Q.abs y ≤ b := Q.le_trans (Q.le_max_left _ _) hv
        have htri := Q.abs_add_le ((Q.one - lam) * x) (lam * y)
        have hmul_eq := Q.add_eqv_congr (q_abs_mul_nonneg_left homl (x := x))
                                        (q_abs_mul_nonneg_left h0 (x := y))
        have hstep := Q.add_le_add (Q.mul_le_mul_of_nonneg_left homl hx)
                                   (Q.mul_le_mul_of_nonneg_left h0 hy)
        exact Q.le_trans (Q.le_of_eqv_right hmul_eq htri) hstep
      · exact ih ys (Q.le_trans (Q.le_max_right _ _) hu) (Q.le_trans (Q.le_max_right _ _) hv)

private theorem listLinf_sub_le_add (u v : List Q) :
    listLinf (listSub u v) ≤ listLinf u + listLinf v := by
  induction u generalizing v with
  | nil =>
    exact Q.le_of_eqv_left q_zero_add_zero
      (Q.add_le_add (listLinf_nonneg []) (listLinf_nonneg v))
  | cons x xs ih =>
    cases v with
    | nil =>
      exact Q.le_of_eqv_left q_zero_add_zero
        (Q.add_le_add (listLinf_nonneg (x :: xs)) (listLinf_nonneg []))
    | cons y ys =>
      unfold listSub listLinf
      apply Q.max_le
      · have htri : Q.abs (x - y) ≤ Q.abs x + Q.abs (-y) := Q.abs_add_le x (-y)
        have hneg := Q.add_eqv_congr (Q.eqv_refl (Q.abs x)) (q_abs_neg_eqv y)
        exact Q.le_trans (Q.le_of_eqv_right hneg htri)
          (Q.add_le_add (Q.le_max_left _ _) (Q.le_max_left _ _))
      · exact Q.le_trans (ih ys) (Q.add_le_add (Q.le_max_right _ _) (Q.le_max_right _ _))

private theorem listLinf_le_one_of_sign (v : List Q)
    (hv : ∀ x ∈ v, x = Q.one ∨ x = -Q.one) : listLinf v ≤ Q.one := by
  induction v with
  | nil => exact q_zero_le_one
  | cons x xs ih =>
    unfold listLinf
    apply Q.max_le
    · rcases hv x (List.Mem.head xs) with rfl | rfl <;> decide
    · exact ih (fun y hy => hv y (List.Mem.tail x hy))

/-- Truncated l_inf cone in Q^{m+2}: the exact convex hull of the hypercube-face dataset
    {0} U ({1} x {+-1}^{m+1}) refuted at depth m+1 by `thm3_hypercube_depth_m_plus_1_impossible`.
    Consists of all vectors (head, tail) in Q^{m+2} with 0 <= head <= 1 and ||tail||_inf <= head. -/
structure HypercubeCone (m : Nat) where
  head : Q
  tail : List Q
  hlen : tail.length = m + 1
  h0 : Q.zero ≤ head
  h1 : head ≤ Q.one
  hcone : listLinf tail ≤ head

def HypercubeCone.toList {m : Nat} (x : HypercubeCone m) : List Q := x.head :: x.tail

/-- Convex combination on `HypercubeCone m`, agreeing definitionally with `listMix`
    on `toList` whenever `0 <= lam <= 1`. -/
def coneMix {m : Nat} (lam : Q) (u v : HypercubeCone m) : HypercubeCone m :=
  if h : Q.zero ≤ lam ∧ lam ≤ Q.one then
    { head := (Q.one - lam) * u.head + lam * v.head
    , tail := listMix lam u.tail v.tail
    , hlen := by rw [listMix_length lam u.tail v.tail (by rw [u.hlen, v.hlen]), u.hlen]
    , h0 := Q.le_of_eqv_left q_zero_add_zero
        (Q.add_le_add (Q.mul_nonneg (Q.sub_nonneg_iff.mpr h.2) u.h0) (Q.mul_nonneg h.1 v.h0))
    , h1 := Q.le_of_eqv_right (q_mix_const lam Q.one)
        (Q.add_le_add (Q.mul_le_mul_of_nonneg_left (Q.sub_nonneg_iff.mpr h.2) u.h1)
                      (Q.mul_le_mul_of_nonneg_left h.1 v.h1))
    , hcone := listLinf_mix_le lam h.1 h.2 u.tail v.tail u.head v.head u.h0 v.h0 u.hcone v.hcone }
  else u

/-- Dataset potential on `HypercubeCone m`: equals 0 at origin `coneOrigin m` and
    `(m + 1)/2` on every hypercube-face vertex `(1, +-1, ..., +-1)`. -/
def coneH0 (m : Nat) (x : HypercubeCone m) : Q :=
  Q.mk' ((m + 1 : Nat) : Int) 2 * x.head

/-- The origin `0 in Q^{m+2}` as an explicit inhabitant of `HypercubeCone m`. -/
def coneOrigin (m : Nat) : HypercubeCone m where
  head := Q.zero
  tail := zeros (m + 1)
  hlen := by
    have hzlen : ∀ k, (zeros k).length = k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => unfold zeros; simp [ih]
    exact hzlen (m + 1)
  h0 := Q.le_refl _
  h1 := q_zero_le_one
  hcone := Q.le_of_eqv (listLinf_zeros (m + 1))

private def liftToHypercubeFace (m : Nat) :
    (T : MartingaleTree (List Q)) →
    MartingaleTree.allLeaves (fun v => v.length = m + 1 ∧ listLinf v ≤ Q.one) T →
    MartingaleTree (HypercubeCone m)
  | MartingaleTree.leaf v, hv =>
      MartingaleTree.leaf
        { head := Q.one, tail := v, hlen := hv.1,
          h0 := q_zero_le_one, h1 := Q.le_refl _, hcone := hv.2 }
  | MartingaleTree.split lam h0 h1 l r, ⟨hl, hr⟩ =>
      MartingaleTree.split lam h0 h1 (liftToHypercubeFace m l hl) (liftToHypercubeFace m r hr)

private theorem signTree_cone_leaves (m : Nat) :
    MartingaleTree.allLeaves (fun v => v.length = m + 1 ∧ listLinf v ≤ Q.one) (signTree (m + 1)) := by
  have hmono : ∀ (P Qp : List Q → Prop) (T : MartingaleTree (List Q)),
      (∀ v, P v → Qp v) → MartingaleTree.allLeaves P T → MartingaleTree.allLeaves Qp T := by
    intro P Qp T hPQ hT
    induction T with
    | leaf g => exact hPQ g hT
    | split _ _ _ l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
  exact hmono _ _ _ (fun v hv => ⟨hv.1, listLinf_le_one_of_sign v hv.2⟩) (signTree_leaves_spec (m + 1))

/-- Exact lift of `hypercubeFaceTree m` into `HypercubeCone m`, whose projection via
    `HypercubeCone.toList` equals `hypercubeFaceTree m` definitionally! -/
def hypercubeFaceConeTree (m : Nat) : MartingaleTree (HypercubeCone m) :=
  liftToHypercubeFace m (signTree (m + 1)) (signTree_cone_leaves m)

private theorem map_liftToHypercubeFace (m : Nat) (T : MartingaleTree (List Q))
    (hT : MartingaleTree.allLeaves (fun v => v.length = m + 1 ∧ listLinf v ≤ Q.one) T) :
    MartingaleTree.map HypercubeCone.toList (liftToHypercubeFace m T hT)
      = MartingaleTree.map (fun v => Q.one :: v) T := by
  induction T with
  | leaf _ => rfl
  | split _ _ _ l r ihl ihr =>
    unfold liftToHypercubeFace MartingaleTree.map
    rw [ihl hT.1, ihr hT.2]

private theorem allLeaves_liftToHypercubeFace (m : Nat) (T : MartingaleTree (List Q))
    (hT : MartingaleTree.allLeaves (fun v => v.length = m + 1 ∧ listLinf v ≤ Q.one) T) :
    MartingaleTree.allLeaves
      (fun v => v.head = Q.one ∧ Q.eqv (coneH0 m v) (Q.mk' ((m + 1 : Nat) : Int) 2))
      (liftToHypercubeFace m T hT) := by
  induction T with
  | leaf v =>
    refine ⟨rfl, ?_⟩
    unfold coneH0 Q.eqv Q.one Q.mk'
    change (((m + 1 : Nat) : Int) * 1) * 2 = ((m + 1 : Nat) : Int) * ((2 * 1 : Nat) : Int)
    omega
  | split _ _ _ l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩

private theorem cone_root_toList {m : Nat} (T : MartingaleTree (HypercubeCone m)) :
    (MartingaleTree.root coneMix T).toList
      = MartingaleTree.root listMix (MartingaleTree.map HypercubeCone.toList T) := by
  induction T with
  | leaf _ => rfl
  | split lam h0 h1 l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.root
    have hmix : (coneMix lam (MartingaleTree.root coneMix l) (MartingaleTree.root coneMix r)).toList
        = listMix lam (MartingaleTree.root coneMix l).toList (MartingaleTree.root coneMix r).toList := by
      unfold coneMix
      simp only [h0, h1, and_self, ↓reduceDIte, HypercubeCone.toList, listMix]
    rw [hmix, ihl, ihr]

private theorem cone_qv_toList {m : Nat} (T : MartingaleTree (HypercubeCone m)) :
    MartingaleTree.expectedQuadVar coneMix (fun u v => listLinfDist u.toList v.toList) T
      = MartingaleTree.expectedQuadVar listMix listLinfDist (MartingaleTree.map HypercubeCone.toList T) := by
  induction T with
  | leaf _ => rfl
  | split lam _ _ l r ihl ihr =>
    unfold MartingaleTree.map MartingaleTree.expectedQuadVar
    rw [cone_root_toList l, cone_root_toList r, ihl, ihr]

private theorem cone_linf_eqv_head {m : Nat} (x : HypercubeCone m) :
    Q.eqv (listLinf x.toList) x.head := by
  unfold HypercubeCone.toList listLinf
  have habs := q_abs_nonneg_eqv x.h0
  apply Q.eqv_of_le_antisymm
  · exact Q.max_le (Q.le_of_eqv habs) x.hcone
  · exact Q.le_of_eqv_left (Q.eqv_symm habs) (Q.le_max_left _ _)

private theorem cone_dist_le_add {m : Nat} (u v : HypercubeCone m) :
    listLinfDist u.toList v.toList ≤ u.head + v.head := by
  unfold listLinfDist HypercubeCone.toList listSub listLinf
  apply Q.max_le
  · have htri : Q.abs (u.head - v.head) ≤ Q.abs u.head + Q.abs (-v.head) := Q.abs_add_le u.head (-v.head)
    have h1 := Q.add_eqv_congr (q_abs_nonneg_eqv u.h0) (Q.eqv_trans (q_abs_neg_eqv v.head) (q_abs_nonneg_eqv v.h0))
    exact Q.le_of_eqv_right h1 htri
  · exact Q.le_trans (listLinf_sub_le_add u.tail v.tail) (Q.add_le_add u.hcone v.hcone)

/-- THEOREM 3(a') — Explicit Non-Vacuity and Exact Dataset Membership in `HypercubeCone m`:
    For EVERY m : Nat, `HypercubeCone m` contains BOTH:
    (1) the origin `0 in Q^{m+2}` with `coneH0 m = 0`, and
    (2) ALL `2^{m+1}` vertices of the exact hypercube-face tree `hypercubeFaceTree m`
        (via `hypercubeFaceConeTree m`, projecting identically onto `hypercubeFaceTree m`),
        each with `head = 1` and `coneH0 m = (m + 1)/2`. -/
theorem thm3_hypercube_dataset_in_cone (m : Nat) :
    (coneOrigin m).toList = zeros (m + 2)
    ∧ Q.eqv (coneH0 m (coneOrigin m)) Q.zero
    ∧ MartingaleTree.map HypercubeCone.toList (hypercubeFaceConeTree m) = hypercubeFaceTree m
    ∧ MartingaleTree.allLeaves
        (fun v => v.head = Q.one ∧ Q.eqv (coneH0 m v) (Q.mk' ((m + 1 : Nat) : Int) 2))
        (hypercubeFaceConeTree m) := by
  refine ⟨rfl, ?_, map_liftToHypercubeFace m (signTree (m + 1)) (signTree_cone_leaves m),
          allLeaves_liftToHypercubeFace m (signTree (m + 1)) (signTree_cone_leaves m)⟩
  unfold coneH0 coneOrigin Q.eqv Q.zero Q.mk'
  change (((m + 1 : Nat) : Int) * 0) * 1 = 0 * ((2 * 1 : Nat) : Int)
  omega

/-- THEOREM 3(a'') — Concrete Instantiation of Depth-m Survival on the Hypercube-Face Cone:
    For EVERY m : Nat and EVERY finite binary martingale tree `T` of depth `<= m` supported
    in `HypercubeCone m` (in particular, EVERY depth `<= m` tree on the hypercube-face dataset
    `{0} U ({1} x {+-1}^{m+1})`), instantiating `thm3_depth_m_tree_survival` concretely on
    `HypercubeCone m` yields the exact origin-support C_m survival bound directly in the ambient
    space `(List Q, listMix, listLinfDist)`:
      `(1/2) * ||root(T_list)||_inf^2 <= E[coneH0 m (T)] - (1/2) * QV(T_list)`!
    Combined with `thm3_hypercube_dataset_in_cone` and `thm3_hypercube_depth_m_plus_1_impossible`,
    this proves non-vacuous separation on the EXACT SAME dataset for every depth `m : Nat`. -/
theorem thm3_hypercube_cone_depth_m_survival (m : Nat)
    (T : MartingaleTree (HypercubeCone m)) (hdepth : T.depth ≤ m) :
    let T_list := MartingaleTree.map HypercubeCone.toList T
    Q.mk' 1 2 * Q.sq (listLinf (MartingaleTree.root listMix T_list))
      ≤ MartingaleTree.expectedVal (coneH0 m) T
        - Q.mk' 1 2 * MartingaleTree.expectedQuadVar listMix listLinfDist T_list := by
  have hsurv := thm3_depth_m_tree_survival
    (mix := coneMix)
    (dist := fun u v => listLinfDist u.toList v.toList)
    (s := HypercubeCone.head)
    (h0 := coneH0 m)
    (m := m)
    (hs_lin := fun lam u v h0l h1l => by
      unfold coneMix
      simp only [h0l, h1l, and_self, ↓reduceDIte]
      exact Q.eqv_refl _)
    (hs_bounds := fun x => ⟨x.h0, x.h1⟩)
    (hdist := fun u v => ⟨listLinf_nonneg _, cone_dist_le_add u v⟩)
    (hleaf := fun g => Q.le_refl _)
    T hdepth
  let r := MartingaleTree.root coneMix T
  have hr_sq : Q.sq r.head ≤ r.head := by
    have hmul := Q.mul_le_mul_of_nonneg_left r.h0 r.h1
    have hone : Q.eqv (r.head * Q.one) r.head := by
      unfold Q.eqv Q.one
      change (r.head.num * 1) * (r.head.den : Int) = r.head.num * ((r.head.den * 1 : Nat) : Int)
      simp only [Nat.mul_one, Int.mul_one]
    exact Q.le_of_eqv_right hone hmul
  have hcoeff : Q.mk' 1 2 ≤ Q.mk' ((m + 1 - T.depth : Nat) : Int) 2 := by
    unfold Q.mk'
    change (1 : Int) * 2 ≤ ((m + 1 - T.depth : Nat) : Int) * 2
    omega
  have hstep1 : Q.mk' 1 2 * Q.sq r.head ≤ Q.mk' ((m + 1 - T.depth : Nat) : Int) 2 * r.head :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left q_zero_le_half hr_sq)
               (Q.mul_le_mul_of_nonneg_right hcoeff r.h0)
  have hroot_eq : (MartingaleTree.root coneMix T).toList
      = MartingaleTree.root listMix (MartingaleTree.map HypercubeCone.toList T) :=
    cone_root_toList T
  have hqv_eq : MartingaleTree.expectedQuadVar coneMix (fun u v => listLinfDist u.toList v.toList) T
      = MartingaleTree.expectedQuadVar listMix listLinfDist (MartingaleTree.map HypercubeCone.toList T) :=
    cone_qv_toList T
  have hnorm_eq : Q.eqv (Q.mk' 1 2 * Q.sq (listLinf (MartingaleTree.root listMix (MartingaleTree.map HypercubeCone.toList T))))
                        (Q.mk' 1 2 * Q.sq r.head) := by
    rw [← hroot_eq]
    exact q_mul_eqv_congr (Q.eqv_refl _) (q_sq_eqv_congr (cone_linf_eqv_head r))
  dsimp only
  rw [← hqv_eq]
  exact Q.le_of_eqv_left hnorm_eq (Q.le_trans hstep1 hsurv)

/-! ### Exact Depth-2 vs Depth-1 Separation on Concrete Algorithm (N=1 SignGD-SD, Candidate A) -/

/-- Candidate A for N=1 l_inf-Steepest Descent (alpha=1, L=1, R=1, f_1 = 1/4):
    x*=(0,0), g*=(0,0), f*=0 (f**=0)
    x0=(1,1), g0=(1/2,0), f0=3/8 (f*0=1/8)
    x1=(1/2,3/2), g1=(1/4,1/4), f1=1/4 (f*1=1/4). -/
def candA_xs : Fin 3 → Vec2
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨1, 1⟩
  | ⟨2, _⟩ => ⟨Q.mk' 1 2, Q.mk' 3 2⟩

def candA_gs : Fin 3 → Vec2
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨Q.mk' 1 2, 0⟩
  | ⟨2, _⟩ => ⟨Q.mk' 1 4, Q.mk' 1 4⟩

def candA_fs : Fin 3 → Q
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Q.mk' 3 8
  | ⟨2, _⟩ => Q.mk' 1 4

def candA_fstar : Fin 3 → Q
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Q.mk' 1 8
  | ⟨2, _⟩ => Q.mk' 1 4

/-- All 6 off-diagonal pairwise Banach co-coercivity inequalities (Depth-0) hold on Candidate A. -/
theorem candA_all_pairwise_cocoercive :
    HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 1) (candA_gs 1) (candA_fs 1) (candA_xs 0) (candA_gs 0) (candA_fs 0)
    ∧ HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 2) (candA_gs 2) (candA_fs 2) (candA_xs 0) (candA_gs 0) (candA_fs 0)
    ∧ HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 0) (candA_gs 0) (candA_fs 0) (candA_xs 1) (candA_gs 1) (candA_fs 1)
    ∧ HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 0) (candA_gs 0) (candA_fs 0) (candA_xs 2) (candA_gs 2) (candA_fs 2)
    ∧ HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 1) (candA_gs 1) (candA_fs 1) (candA_xs 2) (candA_gs 2) (candA_fs 2)
    ∧ HilbertRigidity.PairwiseCocoercive Vec2.l1 (candA_xs 2) (candA_gs 2) (candA_fs 2) (candA_xs 1) (candA_gs 1) (candA_fs 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Clean dyadic Depth-2 binary martingale tree refuting Candidate A:
    u = g0 = (1/2, 0), v = (1/2)g* + (1/2)g1 = (1/8, 1/8), root = (3/4)u + (1/4)v = (13/32, 1/32).
    Depth-2 upper bound = 3/32 = 48/512 < 49/512 = lower bound from g* (exact violation = 1/512)! -/
def candA_dyadic_tree : MartingaleTree Vec2 :=
  MartingaleTree.split (Q.mk' 1 4) (by decide) (by decide)
    (MartingaleTree.leaf (candA_gs 1))
    (MartingaleTree.split (Q.mk' 1 2) (by decide) (by decide)
      (MartingaleTree.leaf (candA_gs 0))
      (MartingaleTree.leaf (candA_gs 2)))

/-- Stronger Depth-2 binary martingale tree refuting Candidate A:
    u = g0 = (1/2, 0), v = (2/3)g* + (1/3)g1 = (1/12, 1/12), root = (3/4)u + (1/4)v = (19/48, 1/48).
    Depth-2 upper bound = 97/1152 < 100/1152 = 25/288 = lower bound from g* (exact violation = 1/384)! -/
def candA_stronger_tree : MartingaleTree Vec2 :=
  MartingaleTree.split (Q.mk' 1 4) (by decide) (by decide)
    (MartingaleTree.leaf (candA_gs 1))
    (MartingaleTree.split (Q.mk' 1 3) (by decide) (by decide)
      (MartingaleTree.leaf (candA_gs 0))
      (MartingaleTree.leaf (candA_gs 2)))

/-- Universal Depth-2 impossibility of Candidate A (via dyadic tree, violation = 1/512):
    NO 1-strongly convex function phi : Vec2 -> Q w.r.t. l_1 interpolates Candidate A! -/
theorem thm3_candA_depth2_impossible_dyadic
    (phi : Vec2 → Q)
    (hsc : IsStronglyConvex Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) Q.one phi)
    (h0_lb : ∀ g : Vec2, Q.mk' 1 2 * Q.sq (Vec2.l1 g) ≤ phi g)
    (h0 : phi (candA_gs 0) ≤ candA_fstar 0)
    (h1 : phi (candA_gs 1) ≤ candA_fstar 1)
    (h2 : phi (candA_gs 2) ≤ candA_fstar 2) : False := by
  have htree := thm2_martingale_tree_soundness Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) Q.one phi hsc candA_dyadic_tree
  have hlb := h0_lb (MartingaleTree.root Vec2.mix candA_dyadic_tree)
  -- Bound expectedVal phi candA_dyadic_tree by replacing phi(g_i) with candA_fstar i
  have hval : MartingaleTree.expectedVal phi candA_dyadic_tree
            ≤ (Q.one - Q.mk' 1 4) * candA_fstar 1
              + Q.mk' 1 4 * ((Q.one - Q.mk' 1 2) * candA_fstar 0 + Q.mk' 1 2 * candA_fstar 2) := by
    unfold candA_dyadic_tree MartingaleTree.expectedVal
    have hR := Q.add_le_add
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.one - Q.mk' 1 2 by decide) h0)
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 2 by decide) h2)
    exact Q.add_le_add
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.one - Q.mk' 1 4 by decide) h1)
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 4 by decide) hR)
  have hub := Q.le_trans htree (Q.add_le_add hval (Q.le_refl _))
  have hcomb := Q.le_trans hlb hub
  have hcontra :
      ((Q.one - Q.mk' 1 4) * candA_fstar 1
        + Q.mk' 1 4 * ((Q.one - Q.mk' 1 2) * candA_fstar 0 + Q.mk' 1 2 * candA_fstar 2))
      - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) candA_dyadic_tree
      < Q.mk' 1 2 * Q.sq (Vec2.l1 (MartingaleTree.root Vec2.mix candA_dyadic_tree)) := by
    decide
  exact Q.not_lt_of_le hcomb hcontra

/-- Universal Depth-2 impossibility of Candidate A (via stronger tree, exact violation = 1/384). -/
theorem thm3_candA_depth2_impossible_stronger
    (phi : Vec2 → Q)
    (hsc : IsStronglyConvex Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) Q.one phi)
    (h0_lb : ∀ g : Vec2, Q.mk' 1 2 * Q.sq (Vec2.l1 g) ≤ phi g)
    (h0 : phi (candA_gs 0) ≤ candA_fstar 0)
    (h1 : phi (candA_gs 1) ≤ candA_fstar 1)
    (h2 : phi (candA_gs 2) ≤ candA_fstar 2) : False := by
  have htree := thm2_martingale_tree_soundness Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) Q.one phi hsc candA_stronger_tree
  have hlb := h0_lb (MartingaleTree.root Vec2.mix candA_stronger_tree)
  have hval : MartingaleTree.expectedVal phi candA_stronger_tree
            ≤ (Q.one - Q.mk' 1 4) * candA_fstar 1
              + Q.mk' 1 4 * ((Q.one - Q.mk' 1 3) * candA_fstar 0 + Q.mk' 1 3 * candA_fstar 2) := by
    unfold candA_stronger_tree MartingaleTree.expectedVal
    have hR := Q.add_le_add
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.one - Q.mk' 1 3 by decide) h0)
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 3 by decide) h2)
    exact Q.add_le_add
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.one - Q.mk' 1 4 by decide) h1)
      (Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 4 by decide) hR)
  have hub := Q.le_trans htree (Q.add_le_add hval (Q.le_refl _))
  have hcomb := Q.le_trans hlb hub
  have hcontra :
      ((Q.one - Q.mk' 1 4) * candA_fstar 1
        + Q.mk' 1 4 * ((Q.one - Q.mk' 1 3) * candA_fstar 0 + Q.mk' 1 3 * candA_fstar 2))
      - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) candA_stronger_tree
      < Q.mk' 1 2 * Q.sq (Vec2.l1 (MartingaleTree.root Vec2.mix candA_stronger_tree)) := by
    decide
  exact Q.not_lt_of_le hcomb hcontra

/-- Exact rational verification of both Depth-2 violations: 1/512 and 1/384. -/
theorem candA_exact_violations :
    let m1 := MartingaleTree.root Vec2.mix candA_dyadic_tree
    let ub1 := ((Q.one - Q.mk' 1 4) * candA_fstar 1
                + Q.mk' 1 4 * ((Q.one - Q.mk' 1 2) * candA_fstar 0 + Q.mk' 1 2 * candA_fstar 2))
               - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) candA_dyadic_tree
    let lb1 := Q.mk' 1 2 * Q.sq (Vec2.l1 m1)
    let m2 := MartingaleTree.root Vec2.mix candA_stronger_tree
    let ub2 := ((Q.one - Q.mk' 1 4) * candA_fstar 1
                + Q.mk' 1 4 * ((Q.one - Q.mk' 1 3) * candA_fstar 0 + Q.mk' 1 3 * candA_fstar 2))
               - Q.mk' 1 2 * Q.one * MartingaleTree.expectedQuadVar Vec2.mix (fun u v => Vec2.l1 (Vec2.sub u v)) candA_stronger_tree
    let lb2 := Q.mk' 1 2 * Q.sq (Vec2.l1 m2)
    Q.eqv (lb1 - ub1) (Q.mk' 1 512) ∧ Q.eqv (lb2 - ub2) (Q.mk' 1 384) := by
  decide

private theorem candA_edge_consts :
    Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 1)))) (Q.mk' 1 4)
    ∧ Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 2)))) (Q.mk' 1 4)
    ∧ Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 1) (candA_gs 2)))) (Q.mk' 1 4)
    ∧ Q.zero ≤ Q.mk' 1 8
    ∧ Q.eqv (Q.mk' 1 8) (Q.mk' 1 8 + Q.zero) := by
  decide

/-- Universal Depth-1 Survival on ALL 3 Edges of Candidate A (against origin support g* = (0,0)):
    For EVERY lam in [0, 1], ALL THREE pairwise convex combinations of {g*, g0, g1} satisfy
    the Depth-1 strong-convexity bound (1/2) ||g_lam||_1^2 <= h_1(g_lam)!
    Together with `thm3_candA_depth2_impossible_dyadic`, this certifies strict separation C_1 != C_2
    even for N = 3, d = 2! -/
theorem candA_depth1_all_edges_survive_origin (lam : Q) (h0 : Q.zero ≤ lam) (h1 : lam ≤ Q.one) :
    -- Edge (g*, g0): g_lam = (lam/2, 0)
    Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 1)))
      ≤ (Q.one - lam) * candA_fstar 0 + lam * candA_fstar 1
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 1)))
    -- Edge (g*, g1): g_lam = (lam/4, lam/4)
    ∧ Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 2)))
      ≤ (Q.one - lam) * candA_fstar 0 + lam * candA_fstar 2
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 2)))
    -- Edge (g0, g1): g_lam = ((2 - lam)/4, lam/4), ||g_lam||_1 = 1/2
    ∧ Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 1) (candA_gs 2)))
      ≤ (Q.one - lam) * candA_fstar 1 + lam * candA_fstar 2
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 1) (candA_gs 2))) := by
  have hln : 0 ≤ lam.num := by change (0 : Int) * (lam.den : Int) ≤ lam.num * 1 at h0; omega
  have hll : lam.num ≤ (lam.den : Int) := by change lam.num * 1 ≤ 1 * (lam.den : Int) at h1; omega
  have hld := Q.den_pos_int lam
  refine ⟨?_, ?_, ?_⟩
  · -- Edge (g*, g0): LHS == lam^2/8 == RHS identically!
    have hnorm : Q.eqv (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 1))) (Q.mk' 1 2 * lam) := by
      unfold Vec2.l1 Vec2.mix Vec2.add Vec2.smul candA_gs Q.eqv Q.abs Q.one
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 2 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 1) * (lam.den * 1) : Nat) : Int)
              + (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 1 : Nat) : Int)
                  + (lam.num * 0) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 1) * (lam.den * 2) : Nat) : Int))
             * ((2 * lam.den : Nat) : Int)
           = (1 * lam.num) * ((((((1 * lam.den) * 1) * (lam.den * 2)) * (((1 * lam.den) * 1) * (lam.den * 1))) : Nat) : Int)
      have ha1 : (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 2 : Nat) : Int)
                   + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int) = lam.num * (lam.den : Int) := by
        simp only [Nat.one_mul, Nat.mul_one, Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one]
        have hp := Int.mul_nonneg hln (Int.le_of_lt hld); omega
      have ha2 : (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 1 : Nat) : Int)
                   + (lam.num * 0) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int) = 0 := by simp
      rw [ha1, ha2]
      simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hsq_eq : Q.eqv (Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 1))))
                        (Q.mk' 1 8 * Q.sq lam) := by
      let u := Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 1))
      unfold Q.eqv at hnorm; unfold Q.eqv Q.sq
      change (1 * (u.num * u.num)) * ((8 * (lam.den * lam.den) : Nat) : Int)
           = (1 * (lam.num * lam.num)) * ((2 * (u.den * u.den) : Nat) : Int)
      change u.num * ((2 * lam.den : Nat) : Int) = (1 * lam.num) * (u.den : Int) at hnorm
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((8 : Nat) : Int) = 8 from rfl] at hnorm ⊢
      have hs : (u.num * (2 * (lam.den : Int))) * (u.num * (2 * (lam.den : Int)))
              = (1 * lam.num * (u.den : Int)) * (1 * lam.num * (u.den : Int)) := by rw [hnorm]
      grind
    have hd_eq : Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 1)))) (Q.mk' 1 4) := candA_edge_consts.1
    have hrhs_eq : Q.eqv
        ((Q.one - lam) * candA_fstar 0 + lam * candA_fstar 1
         - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 1))))
        (Q.mk' 1 8 * Q.sq lam) := by
      let d2 := Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 1)))
      unfold Q.eqv at hd_eq; unfold candA_fstar Q.eqv Q.one Q.sq
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 8 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int))
               * (((2 * (lam.den * (1 * lam.den))) * d2.den : Nat) : Int)
               + (-(1 * (lam.num * (1 * (lam.den : Int) + (-lam.num) * 1)) * d2.num))
                 * ((((1 * lam.den) * 1) * (lam.den * 8) : Nat) : Int))
              * ((8 * (lam.den * lam.den) : Nat) : Int))
           = (1 * (lam.num * lam.num))
             * (((((1 * lam.den) * 1) * (lam.den * 8)) * ((2 * (lam.den * (1 * lam.den))) * d2.den) : Nat) : Int)
      change d2.num * 4 = 1 * (d2.den : Int) at hd_eq
      simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
        show ((8 : Nat) : Int) = 8 from rfl] at hd_eq ⊢
      grind
    exact Q.le_of_eqv (Q.eqv_trans hsq_eq (Q.eqv_symm hrhs_eq))
  · -- Edge (g*, g1): LHS = lam^2/8 <= (lam + lam^2)/8 = RHS!
    have hnorm : Q.eqv (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 2))) (Q.mk' 1 2 * lam) := by
      unfold Vec2.l1 Vec2.mix Vec2.add Vec2.smul candA_gs Q.eqv Q.abs Q.one
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 1) * (lam.den * 4) : Nat) : Int)
              + (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                  + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 1) * (lam.den * 4) : Nat) : Int))
             * ((2 * lam.den : Nat) : Int)
           = (1 * lam.num) * ((((((1 * lam.den) * 1) * (lam.den * 4)) * (((1 * lam.den) * 1) * (lam.den * 4))) : Nat) : Int)
      have ha1 : (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                   + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int) = lam.num * (lam.den : Int) := by
        simp only [Nat.one_mul, Nat.mul_one, Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one]
        have hp := Int.mul_nonneg hln (Int.le_of_lt hld); omega
      rw [ha1]
      simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
        show ((4 : Nat) : Int) = 4 from rfl]; grind
    have hsq_eq : Q.eqv (Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 2))))
                        (Q.mk' 1 8 * Q.sq lam) := by
      let u := Vec2.l1 (Vec2.mix lam (candA_gs 0) (candA_gs 2))
      unfold Q.eqv at hnorm; unfold Q.eqv Q.sq
      change (1 * (u.num * u.num)) * ((8 * (lam.den * lam.den) : Nat) : Int)
           = (1 * (lam.num * lam.num)) * ((2 * (u.den * u.den) : Nat) : Int)
      change u.num * ((2 * lam.den : Nat) : Int) = (1 * lam.num) * (u.den : Int) at hnorm
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((8 : Nat) : Int) = 8 from rfl] at hnorm ⊢
      have hs : (u.num * (2 * (lam.den : Int))) * (u.num * (2 * (lam.den : Int)))
              = (1 * lam.num * (u.den : Int)) * (1 * lam.num * (u.den : Int)) := by rw [hnorm]
      grind
    have hd_eq : Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 2)))) (Q.mk' 1 4) := candA_edge_consts.2.1
    have hrhs_eq : Q.eqv
        ((Q.one - lam) * candA_fstar 0 + lam * candA_fstar 2
         - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 2))))
        (Q.mk' 1 8 * lam + Q.mk' 1 8 * Q.sq lam) := by
      let d2 := Q.sq (Vec2.l1 (Vec2.sub (candA_gs 0) (candA_gs 2)))
      unfold Q.eqv at hd_eq; unfold candA_fstar Q.eqv Q.one Q.sq
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int))
               * (((2 * (lam.den * (1 * lam.den))) * d2.den : Nat) : Int)
               + (-(1 * (lam.num * (1 * (lam.den : Int) + (-lam.num) * 1)) * d2.num))
                 * ((((1 * lam.den) * 1) * (lam.den * 4) : Nat) : Int))
              * (((8 * lam.den) * (8 * (lam.den * lam.den)) : Nat) : Int))
           = ((1 * lam.num) * ((8 * (lam.den * lam.den) : Nat) : Int)
              + (1 * (lam.num * lam.num)) * ((8 * lam.den : Nat) : Int))
             * (((((1 * lam.den) * 1) * (lam.den * 4)) * ((2 * (lam.den * (1 * lam.den))) * d2.den) : Nat) : Int)
      change d2.num * 4 = 1 * (d2.den : Int) at hd_eq
      simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
        show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl] at hd_eq ⊢
      grind
    have hstep : Q.mk' 1 8 * Q.sq lam ≤ Q.mk' 1 8 * lam + Q.mk' 1 8 * Q.sq lam := by
      have hnn := Q.mul_nonneg candA_edge_consts.2.2.2.1 h0
      have h0l : Q.eqv (Q.mk' 1 8 * Q.sq lam) (Q.zero + Q.mk' 1 8 * Q.sq lam) := by
        let a := Q.mk' 1 8 * Q.sq lam; unfold Q.eqv Q.zero
        change a.num * ((1 * a.den : Nat) : Int) = (0 * (a.den : Int) + a.num * 1) * (a.den : Int)
        simp only [Nat.one_mul]; grind
      exact Q.le_of_eqv_left h0l (Q.add_le_add hnn (Q.le_refl _))
    exact Q.le_of_eqv_left hsq_eq (Q.le_of_eqv_right (Q.eqv_symm hrhs_eq) hstep)
  · -- Edge (g0, g1): ||g_lam||_1 == 1/2, LHS = 1/8 <= (1 + lam^2)/8 = RHS!
    have hnorm : Q.eqv (Vec2.l1 (Vec2.mix lam (candA_gs 1) (candA_gs 2))) (Q.mk' 1 2) := by
      unfold Vec2.l1 Vec2.mix Vec2.add Vec2.smul candA_gs Q.eqv Q.abs Q.one
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 1 * ((lam.den * 4 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 2 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 1) * (lam.den * 4) : Nat) : Int)
              + (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                  + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int)
              * ((((1 * lam.den) * 2) * (lam.den * 4) : Nat) : Int))
             * 2
           = 1 * ((((((1 * lam.den) * 2) * (lam.den * 4)) * (((1 * lam.den) * 1) * (lam.den * 4))) : Nat) : Int)
      have ha1 : (((1 * (lam.den : Int) + (-lam.num) * 1) * 1 * ((lam.den * 4 : Nat) : Int)
                   + (lam.num * 1) * (((1 * lam.den) * 2 : Nat) : Int)).natAbs : Int)
                 = (4 * (lam.den : Int) - 2 * lam.num) * (lam.den : Int) := by
        have hv : (1 * (lam.den : Int) + (-lam.num) * 1) * 1 * ((lam.den * 4 : Nat) : Int)
                  + (lam.num * 1) * (((1 * lam.den) * 2 : Nat) : Int)
                = (4 * (lam.den : Int) - 2 * lam.num) * (lam.den : Int) := by
          simp only [Nat.one_mul, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
            show ((4 : Nat) : Int) = 4 from rfl]; grind
        rw [hv]
        have hp := Int.mul_nonneg (show 0 ≤ 4 * (lam.den : Int) - 2 * lam.num by omega) (Int.le_of_lt hld)
        omega
      have ha2 : (((1 * (lam.den : Int) + (-lam.num) * 1) * 0 * ((lam.den * 4 : Nat) : Int)
                   + (lam.num * 1) * (((1 * lam.den) * 1 : Nat) : Int)).natAbs : Int) = lam.num * (lam.den : Int) := by
        simp only [Nat.one_mul, Nat.mul_one, Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one]
        have hp := Int.mul_nonneg hln (Int.le_of_lt hld); omega
      rw [ha1, ha2]
      simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
        show ((4 : Nat) : Int) = 4 from rfl]; grind
    have hsq_eq : Q.eqv (Q.mk' 1 2 * Q.sq (Vec2.l1 (Vec2.mix lam (candA_gs 1) (candA_gs 2))))
                        (Q.mk' 1 8) := by
      let u := Vec2.l1 (Vec2.mix lam (candA_gs 1) (candA_gs 2))
      unfold Q.eqv at hnorm; unfold Q.eqv Q.sq
      change (1 * (u.num * u.num)) * 8 = 1 * ((2 * (u.den * u.den) : Nat) : Int)
      change u.num * 2 = 1 * (u.den : Int) at hnorm
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
      have hs : (u.num * 2) * (u.num * 2) = (1 * (u.den : Int)) * (1 * (u.den : Int)) := by rw [hnorm]
      grind
    have hd_eq : Q.eqv (Q.sq (Vec2.l1 (Vec2.sub (candA_gs 1) (candA_gs 2)))) (Q.mk' 1 4) := candA_edge_consts.2.2.1
    have hrhs_eq : Q.eqv
        ((Q.one - lam) * candA_fstar 1 + lam * candA_fstar 2
         - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (Vec2.l1 (Vec2.sub (candA_gs 1) (candA_gs 2))))
        (Q.mk' 1 8 + Q.mk' 1 8 * Q.sq lam) := by
      let d2 := Q.sq (Vec2.l1 (Vec2.sub (candA_gs 1) (candA_gs 2)))
      unfold Q.eqv at hd_eq; unfold candA_fstar Q.eqv Q.one Q.sq
      change ((((1 * (lam.den : Int) + (-lam.num) * 1) * 1 * ((lam.den * 4 : Nat) : Int)
                + (lam.num * 1) * (((1 * lam.den) * 8 : Nat) : Int))
               * (((2 * (lam.den * (1 * lam.den))) * d2.den : Nat) : Int)
               + (-(1 * (lam.num * (1 * (lam.den : Int) + (-lam.num) * 1)) * d2.num))
                 * ((((1 * lam.den) * 8) * (lam.den * 4) : Nat) : Int))
              * ((8 * (8 * (lam.den * lam.den)) : Nat) : Int))
           = (1 * ((8 * (lam.den * lam.den) : Nat) : Int) + (1 * (lam.num * lam.num)) * 8)
             * (((((1 * lam.den) * 8) * (lam.den * 4)) * ((2 * (lam.den * (1 * lam.den))) * d2.den) : Nat) : Int)
      change d2.num * 4 = 1 * (d2.den : Int) at hd_eq
      simp only [Nat.one_mul, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
        show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl] at hd_eq ⊢
      grind
    have hstep : Q.mk' 1 8 ≤ Q.mk' 1 8 + Q.mk' 1 8 * Q.sq lam := by
      have hnn := Q.mul_nonneg candA_edge_consts.2.2.2.1 (Q.sq_nonneg lam)
      have h0r : Q.eqv (Q.mk' 1 8) (Q.mk' 1 8 + Q.zero) := candA_edge_consts.2.2.2.2
      exact Q.le_of_eqv_left h0r (Q.add_le_add (Q.le_refl _) hnn)
    exact Q.le_of_eqv_left hsq_eq (Q.le_of_eqv_right (Q.eqv_symm hrhs_eq) hstep)

end MartingaleHierarchy
end BanachPEP
