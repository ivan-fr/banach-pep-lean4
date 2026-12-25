/-
  BanachPEP/ConvexSDSeparation.lean
  Theorem 5 — Breakdown of the Drori-Teboulle 1/(4N+2) Rate and Over-Relaxation
  in Non-Euclidean Steepest Descent (SignGD-SD, Gauss-Southwell CD, Spectral Muon-SD).

  We prove universally (ZERO sorry, ZERO native_decide, ZERO custom axioms):
  1. Universal Depth-0 Upper Bound for N=1 l_inf-Steepest Descent for ALL alpha in (0, 2):
       2 * (1 + 2*alpha - alpha^2) * f_1 <= R^2  (=> f_1 <= R^2/4 at alpha=1, 2*R^2/7 at alpha=3/2).
  2. Universal 45-Degree Isometry between (R^2, l_inf) and (R^2, l_1):
       Transfers every 2D SignGD-SD witness identically to Gauss-Southwell Coordinate Descent (l_1-SD).
  3. Arbitrary-Dimension (List Q) Unnormalized l_1 Cauchy-Schwarz & Global 1-Strong Convexity:
     - For ALL equal-length lists v, p : List Q with AllPos p:
         (sum |v_j|)^2 <= (sum p_j) * sum (v_j^2 / p_j).
     - Therefore EVERY shifted weighted quadratic
         phi_r(g) = f*_r + <x_r, g - g_r> + (1/2) sum (g_j - g_{r,j})^2 / p_{r,j}
       with sum(p_r) == 1, p_{r,j} > 0 is UNIVERSALLY 1-strongly convex w.r.t. l_1 on ALL of Q^d!
     - And the pointwise maximum phi(g) = max_r phi_r(g) is UNIVERSALLY 1-strongly convex w.r.t. l_1!
  4. Universal Soundness Bridge (`thm5_checkDualMaxCert_sound`):
     Bridges our executable rational certificate checker `checkDualMaxCert` to:
       (a) Global 1-strong convexity of phi = max_r phi_r w.r.t. l_1 on all length-d vectors;
       (b) Exact dual interpolation phi(g_s) == f*_s and global affine lower support
           forall g, f*_s + <x_s, g - g_s> <= phi(g) (i.e. x_s in dphi(g_s)) for every s;
       (c) Exact Fenchel conjugate lower bound f(x_N) >= <x_N, g_test> - phi(g_test) >= fn_lb!
  5. Certified Explicit Strict-Sign (Zero Tie-Breaking!) C^{1,1} Separation Instantiations
     for N = 1 (alpha = 1, 3/2) and N = 2..6 (alpha = 1):
     - N=1, alpha=1:   1394001197971/6000000000000 = 0.232334 > 1/6 (1.394x, exact 1.3940x Drori-Teboulle!)
     - N=1, alpha=3/2: 9151174399583921/35441835000000000 = 0.258203 > 2.0656*(1/8) (2.066x Euclidean, strictly > alpha=1!)
     - N=2..5, alpha=1: strictly rising 1.6246x, 1.7892x, 1.8883x, 1.9439x;
     - N=6, alpha=1:   0.078378 > 2.0378*(1/26) (2.038x Drori-Teboulle!) with Fejer norm ||x_6||_inf = 2101021/1000000 > 2!
-/
import BanachPEP.MartingaleHierarchy

namespace BanachPEP

open Q

namespace ConvexSDSeparation

/-! ### Part 1: Universal Depth-0 Upper Bound for N=1 l_inf-Steepest Descent -/

/-- THEOREM 5(a) — Universal Depth-0 Upper Bound for N=1 Banach Steepest Descent:
    For ANY alpha, g0_norm, f0, f1, R : Q with c = 1 + 2*alpha - alpha^2 > 0,
    if descent lemma f1 <= f0 - alpha*(1 - alpha/2)*g0_norm^2 and
    Banach co-coercivity f0 <= g0_norm * R - (1/2)*g0_norm^2 hold, then:
      2 * (1 + 2*alpha - alpha^2) * f1 <= R^2!
    (At alpha = 1: f1 <= R^2/4; at alpha = 3/2: f1 <= 2*R^2/7.) -/
theorem thm5_depth0_n1_upper_bound (alpha g0_norm f0 f1 R : Q)
    (hc_pos : Q.zero < Q.one + Q.ofNat 2 * alpha - Q.sq alpha)
    (hdesc : f1 ≤ f0 - alpha * (Q.one - Q.mk' 1 2 * alpha) * Q.sq g0_norm)
    (hcoco : f0 ≤ g0_norm * R - Q.mk' 1 2 * Q.sq g0_norm) :
    Q.ofNat 2 * (Q.one + Q.ofNat 2 * alpha - Q.sq alpha) * f1 ≤ Q.sq R := by
  let c := Q.one + Q.ofNat 2 * alpha - Q.sq alpha
  have hsum := Q.le_trans hdesc (Q.add_le_add hcoco (Q.le_refl _))
  have hcomb : f1 ≤ g0_norm * R - Q.mk' 1 2 * c * Q.sq g0_norm := by
    have heq : Q.eqv
        ((g0_norm * R - Q.mk' 1 2 * Q.sq g0_norm) - alpha * (Q.one - Q.mk' 1 2 * alpha) * Q.sq g0_norm)
        (g0_norm * R - Q.mk' 1 2 * c * Q.sq g0_norm) := by
      let gr := g0_norm * R; let g2 := Q.sq g0_norm
      unfold c Q.eqv Q.one Q.ofNat Q.sq
      change (((gr.num * ((2 * g2.den : Nat) : Int) + (-(1 * g2.num)) * (gr.den : Int))
               * (((alpha.den * (1 * (2 * alpha.den))) * g2.den : Nat) : Int)
               + (-(alpha.num * (1 * ((2 * alpha.den : Nat) : Int) + (-(1 * alpha.num)) * 1) * g2.num))
                 * ((gr.den * (2 * g2.den) : Nat) : Int))
              * ((gr.den * ((2 * (((1 * (1 * alpha.den)) * (alpha.den * alpha.den)))) * g2.den) : Nat) : Int))
           = ((gr.num * ((2 * (((1 * (1 * alpha.den)) * (alpha.den * alpha.den))) * g2.den : Nat) : Int)
               + (-(1 * ((1 * ((1 * alpha.den : Nat) : Int) + (2 * alpha.num) * 1) * ((alpha.den * alpha.den : Nat) : Int)
                         + (-(alpha.num * alpha.num)) * ((1 * (1 * alpha.den) : Nat) : Int)) * g2.num))
                 * (gr.den : Int))
              * (((gr.den * (2 * g2.den)) * ((alpha.den * (1 * (2 * alpha.den))) * g2.den) : Nat) : Int))
      simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
      grind
    exact Q.le_of_eqv_right heq hsum
  have h2c_nn : Q.zero ≤ Q.ofNat 2 * c := Q.mul_nonneg (by decide) (Q.le_of_lt hc_pos)
  have hmul := Q.mul_le_mul_of_nonneg_left h2c_nn hcomb
  have hsos : Q.ofNat 2 * c * (g0_norm * R - Q.mk' 1 2 * c * Q.sq g0_norm) ≤ Q.sq R := by
    apply Q.sub_nonneg_iff.mp
    have hsq_nn : Q.zero ≤ Q.sq (R - c * g0_norm) := Q.sq_nonneg _
    have hid : Q.eqv (Q.sq (R - c * g0_norm))
                     (Q.sq R - Q.ofNat 2 * c * (g0_norm * R - Q.mk' 1 2 * c * Q.sq g0_norm)) := by
      unfold Q.eqv Q.sq Q.ofNat
      change ((R.num * ((c.den * g0_norm.den : Nat) : Int) + (-(c.num * g0_norm.num)) * (R.den : Int))
              * (R.num * ((c.den * g0_norm.den : Nat) : Int) + (-(c.num * g0_norm.num)) * (R.den : Int)))
             * (((R.den * R.den) * ((1 * c.den) * ((g0_norm.den * R.den) * ((2 * c.den) * (g0_norm.den * g0_norm.den)))) : Nat) : Int)
           = ((R.num * R.num) * (((1 * c.den) * ((g0_norm.den * R.den) * ((2 * c.den) * (g0_norm.den * g0_norm.den))) : Nat) : Int)
              + (-((2 * c.num) * ((g0_norm.num * R.num) * (((2 * c.den) * (g0_norm.den * g0_norm.den) : Nat) : Int)
                                  + (-(1 * c.num * (g0_norm.num * g0_norm.num))) * ((g0_norm.den * R.den : Nat) : Int))))
                * ((R.den * R.den : Nat) : Int))
             * (((R.den * (c.den * g0_norm.den)) * (R.den * (c.den * g0_norm.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]
      grind
    exact Q.le_of_eqv_right hid hsq_nn
  exact Q.le_trans hmul hsos

/-! ### Part 2: Universal 45-Degree Isometry Between (R^2, l_inf) and (R^2, l_1) -/

/-- 45-degree linear map T(x, y) = ((x+y)/2, (x-y)/2) from (R^2, l_inf) onto (R^2, l_1). -/
def rot45 (u : Vec2) : Vec2 :=
  ⟨Q.mk' 1 2 * (u.x + u.y), Q.mk' 1 2 * (u.x - u.y)⟩

/-- Adjoint map T*(a, b) = (a + b, a - b) from (R^2, l_1) onto (R^2, l_inf). -/
def rot45Dual (g : Vec2) : Vec2 :=
  ⟨g.x + g.y, g.x - g.y⟩

/-- THEOREM 5(b) — Exact 45-Degree Isometric Equivalence of (R^2, l_inf) and (R^2, l_1):
    Transfers EVERY 2D SignGD-SD witness identically to Gauss-Southwell Coordinate Descent (l_1-SD). -/
theorem thm5_l1_linf_2d_isometry (u g : Vec2) :
    Q.eqv (Vec2.l1 (rot45 u)) (Vec2.linf u)
    ∧ Q.eqv (Vec2.linf (rot45Dual g)) (Vec2.l1 g)
    ∧ Q.eqv (Vec2.dot (rot45Dual g) (rot45 u)) (Vec2.dot g u) := by
  have hmax_abs : ∀ a b : Q, Q.eqv (Q.max (Q.abs (a + b)) (Q.abs (a - b))) (Q.abs a + Q.abs b) := by
    intro a b
    apply Q.eqv_of_le_antisymm
    · apply Q.max_le
      · exact Q.abs_add_le a b
      · have hneg : Q.eqv (Q.abs (-b)) (Q.abs b) := by
          unfold Q.eqv Q.abs; change ((-b.num).natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (b.den : Int)
          have h : ((-b.num).natAbs : Int) = (b.num.natAbs : Int) := by omega
          rw [h]
        exact Q.le_of_eqv_right (Q.add_eqv_congr (Q.eqv_refl _) hneg) (Q.abs_add_le a (-b))
    · by_cases ha : 0 ≤ a.num <;> by_cases hb : 0 ≤ b.num
      · have e1 : Q.eqv (Q.abs a + Q.abs b) (a + b) := by
          have ea : Q.eqv (Q.abs a) a := by
            unfold Q.eqv Q.abs; change (a.num.natAbs : Int) * (a.den : Int) = a.num * (a.den : Int)
            have h : (a.num.natAbs : Int) = a.num := by omega
            rw [h]
          have eb : Q.eqv (Q.abs b) b := by
            unfold Q.eqv Q.abs; change (b.num.natAbs : Int) * (b.den : Int) = b.num * (b.den : Int)
            have h : (b.num.natAbs : Int) = b.num := by omega
            rw [h]
          exact Q.add_eqv_congr ea eb
        exact Q.le_of_eqv_left e1 (Q.le_trans (Q.le_abs_self (a + b)) (Q.le_max_left _ _))
      · have e1 : Q.eqv (Q.abs a + Q.abs b) (a - b) := by
          have ea : Q.eqv (Q.abs a) a := by
            unfold Q.eqv Q.abs; change (a.num.natAbs : Int) * (a.den : Int) = a.num * (a.den : Int)
            have h : (a.num.natAbs : Int) = a.num := by omega
            rw [h]
          have eb : Q.eqv (Q.abs b) (-b) := by
            unfold Q.eqv Q.abs; change (b.num.natAbs : Int) * (b.den : Int) = (-b.num) * (b.den : Int)
            have h : (b.num.natAbs : Int) = -b.num := by omega
            rw [h]
          exact Q.add_eqv_congr ea eb
        exact Q.le_of_eqv_left e1 (Q.le_trans (Q.le_abs_self (a - b)) (Q.le_max_right _ _))
      · have e1 : Q.eqv (Q.abs a + Q.abs b) (-(a - b)) := by
          have ea : Q.eqv (Q.abs a) (-a) := by
            unfold Q.eqv Q.abs; change (a.num.natAbs : Int) * (a.den : Int) = (-a.num) * (a.den : Int)
            have h : (a.num.natAbs : Int) = -a.num := by omega
            rw [h]
          have eb : Q.eqv (Q.abs b) b := by
            unfold Q.eqv Q.abs; change (b.num.natAbs : Int) * (b.den : Int) = b.num * (b.den : Int)
            have h : (b.num.natAbs : Int) = b.num := by omega
            rw [h]
          have e2 : Q.eqv (-a + b) (-(a - b)) := by
            unfold Q.eqv; change ((-a.num) * (b.den : Int) + b.num * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
                               = (-(a.num * (b.den : Int) + (-b.num) * (a.den : Int))) * ((a.den * b.den : Nat) : Int); grind
          exact Q.eqv_trans (Q.add_eqv_congr ea eb) e2
        exact Q.le_of_eqv_left e1 (Q.le_trans (Q.neg_le_abs_self (a - b)) (Q.le_max_right _ _))
      · have e1 : Q.eqv (Q.abs a + Q.abs b) (-(a + b)) := by
          have ea : Q.eqv (Q.abs a) (-a) := by
            unfold Q.eqv Q.abs; change (a.num.natAbs : Int) * (a.den : Int) = (-a.num) * (a.den : Int)
            have h : (a.num.natAbs : Int) = -a.num := by omega
            rw [h]
          have eb : Q.eqv (Q.abs b) (-b) := by
            unfold Q.eqv Q.abs; change (b.num.natAbs : Int) * (b.den : Int) = (-b.num) * (b.den : Int)
            have h : (b.num.natAbs : Int) = -b.num := by omega
            rw [h]
          have e2 : Q.eqv (-a + -b) (-(a + b)) := by
            unfold Q.eqv; change ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
                               = (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int); grind
          exact Q.eqv_trans (Q.add_eqv_congr ea eb) e2
        exact Q.le_of_eqv_left e1 (Q.le_trans (Q.neg_le_abs_self (a + b)) (Q.le_max_left _ _))
  refine ⟨?_, ?_, ?_⟩
  · let a := Q.mk' 1 2 * (u.x + u.y)
    let b := Q.mk' 1 2 * (u.x - u.y)
    have hab1 : Q.eqv (a + b) u.x := by
      unfold a b Q.eqv
      change (1 * (u.x.num * (u.y.den : Int) + u.y.num * (u.x.den : Int)) * ((2 * (u.x.den * u.y.den) : Nat) : Int)
              + 1 * (u.x.num * (u.y.den : Int) + (-u.y.num) * (u.x.den : Int)) * ((2 * (u.x.den * u.y.den) : Nat) : Int))
             * (u.x.den : Int)
           = u.x.num * (((2 * (u.x.den * u.y.den)) * (2 * (u.x.den * u.y.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hab2 : Q.eqv (a - b) u.y := by
      unfold a b Q.eqv
      change (1 * (u.x.num * (u.y.den : Int) + u.y.num * (u.x.den : Int)) * ((2 * (u.x.den * u.y.den) : Nat) : Int)
              + (-(1 * (u.x.num * (u.y.den : Int) + (-u.y.num) * (u.x.den : Int)))) * ((2 * (u.x.den * u.y.den) : Nat) : Int))
             * (u.y.den : Int)
           = u.y.num * (((2 * (u.x.den * u.y.den)) * (2 * (u.x.den * u.y.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hmax_eq : Q.eqv (Q.max (Q.abs (a + b)) (Q.abs (a - b))) (Q.max (Q.abs u.x) (Q.abs u.y)) := by
      apply Q.eqv_of_le_antisymm
      · apply Q.max_le
        · exact Q.le_of_eqv_left (Q.abs_eqv_congr hab1) (Q.le_max_left _ _)
        · exact Q.le_of_eqv_left (Q.abs_eqv_congr hab2) (Q.le_max_right _ _)
      · apply Q.max_le
        · exact Q.le_of_eqv_left (Q.abs_eqv_congr (Q.eqv_symm hab1)) (Q.le_max_left _ _)
        · exact Q.le_of_eqv_left (Q.abs_eqv_congr (Q.eqv_symm hab2)) (Q.le_max_right _ _)
    exact Q.eqv_trans (Q.eqv_symm (hmax_abs a b)) hmax_eq
  · exact hmax_abs g.x g.y
  · unfold Vec2.dot rot45Dual rot45 Q.eqv
    change ((g.x.num * (g.y.den : Int) + g.y.num * (g.x.den : Int))
            * (1 * (u.x.num * (u.y.den : Int) + u.y.num * (u.x.den : Int)))
            * (((g.x.den * g.y.den) * (2 * (u.x.den * u.y.den)) : Nat) : Int)
            + (g.x.num * (g.y.den : Int) + (-g.y.num) * (g.x.den : Int))
            * (1 * (u.x.num * (u.y.den : Int) + (-u.y.num) * (u.x.den : Int)))
            * (((g.x.den * g.y.den) * (2 * (u.x.den * u.y.den)) : Nat) : Int))
           * (((g.x.den * u.x.den) * (g.y.den * u.y.den) : Nat) : Int)
         = (g.x.num * u.x.num * ((g.y.den * u.y.den : Nat) : Int)
            + g.y.num * u.y.num * ((g.x.den * u.x.den : Nat) : Int))
           * ((((g.x.den * g.y.den) * (2 * (u.x.den * u.y.den)))
               * ((g.x.den * g.y.den) * (2 * (u.x.den * u.y.den))) : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
    grind

/-! ### Part 3: Arbitrary-Dimension Weighted-Quadratic Dual-Max Strong Convexity -/

def listSum : List Q → Q
  | [] => Q.zero
  | x :: xs => x + listSum xs

def listL1 : List Q → Q
  | [] => Q.zero
  | x :: xs => Q.abs x + listL1 xs

def listLInf : List Q → Q
  | [] => Q.zero
  | x :: xs => Q.max (Q.abs x) (listLInf xs)

def listDot : List Q → List Q → Q
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => Q.zero

def listSub : List Q → List Q → List Q
  | x :: xs, y :: ys => (x - y) :: listSub xs ys
  | _, _ => []

def listMix (lam : Q) : List Q → List Q → List Q
  | x :: xs, y :: ys => ((Q.one - lam) * x + lam * y) :: listMix lam xs ys
  | _, _ => []

def listWeightedSq : List Q → List Q → Q
  | v :: vs, p :: ps =>
      (if h : Q.zero < p then Q.sq v * Q.invPos p h else Q.zero) + listWeightedSq vs ps
  | _, _ => Q.zero

def AllPos : List Q → Prop
  | [] => True
  | p :: ps => Q.zero < p ∧ AllPos ps

def allPosBool : List Q → Bool
  | [] => true
  | p :: ps => decide (Q.zero < p) && allPosBool ps

theorem allPos_of_bool {p : List Q} (h : allPosBool p = true) : AllPos p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    unfold allPosBool at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true h1, ih h2⟩

theorem listL1_nonneg (v : List Q) : Q.zero ≤ listL1 v := by
  induction v with
  | nil => exact Q.le_refl Q.zero
  | cons x xs ih =>
    unfold listL1
    have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
    exact Q.le_of_eqv_left hz (Q.add_le_add (Q.abs_nonneg x) ih)

theorem listSum_nonneg_of_allPos {p : List Q} (hp : AllPos p) : Q.zero ≤ listSum p := by
  induction p with
  | nil => exact Q.le_refl Q.zero
  | cons x xs ih =>
    unfold listSum
    have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
    exact Q.le_of_eqv_left hz (Q.add_le_add (Q.le_of_lt hp.1) (ih hp.2))

theorem listWeightedSq_nonneg {v p : List Q} : Q.zero ≤ listWeightedSq v p := by
  induction v generalizing p with
  | nil => exact Q.le_refl Q.zero
  | cons x xs ih =>
    cases p with
    | nil => exact Q.le_refl Q.zero
    | cons y ys =>
      unfold listWeightedSq
      have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
      have hterm : Q.zero ≤ (if h : Q.zero < y then Q.sq x * Q.invPos y h else Q.zero) := by
        split
        · rename_i hy
          have hinv : Q.zero ≤ Q.invPos y hy := by
            have := Q.den_pos_int y
            change (0 : Int) * (y.num.toNat : Int) ≤ (y.den : Int) * 1; omega
          exact Q.mul_nonneg (Q.sq_nonneg x) hinv
        · exact Q.le_refl Q.zero
      exact Q.le_of_eqv_left hz (Q.add_le_add hterm (ih (p := ys)))

/-- Scalar Cauchy-Schwarz step via direct integer SOS identity (zero Q-fraction blowup):
    For p0 > 0, P >= 0, W >= 0 with B^2 <= P * W:
      (A + B)^2 <= (p0 + P) * (A^2 / p0 + W). -/
private theorem scalar_cs_step (A B p0 P W : Q)
    (hp0 : Q.zero < p0) (hP : Q.zero ≤ P) (hW : Q.zero ≤ W)
    (hIH : Q.sq B ≤ P * W) :
    Q.sq (A + B) ≤ (p0 + P) * (Q.sq A * Q.invPos p0 hp0 + W) := by
  have hp0n : 0 < p0.num := by
    change (0 : Int) * (p0.den : Int) < p0.num * 1 at hp0; omega
  have hPn : 0 ≤ P.num := by
    change (0 : Int) * (P.den : Int) ≤ P.num * 1 at hP; omega
  have hWn : 0 ≤ W.num := by
    change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hW; omega
  have hto : (p0.num.toNat : Int) = p0.num := Int.toNat_of_nonneg (Int.le_of_lt hp0n)
  have ha := Q.den_pos_int A; have hb := Q.den_pos_int B
  have hdp := Q.den_pos_int p0; have hdP := Q.den_pos_int P; have hdw := Q.den_pos_int W
  change (B.num * B.num) * ((P.den * W.den : Nat) : Int)
       ≤ (P.num * W.num) * ((B.den * B.den : Nat) : Int) at hIH
  simp only [Int.natCast_mul] at hIH
  unfold Q.sq Q.invPos
  change ((A.num * (B.den : Int) + B.num * (A.den : Int)) * (A.num * (B.den : Int) + B.num * (A.den : Int)))
         * (((p0.den * P.den) * (((A.den * A.den) * p0.num.toNat) * W.den) : Nat) : Int)
       ≤ ((p0.num * (P.den : Int) + P.num * (p0.den : Int))
          * ((A.num * A.num * (p0.den : Int)) * (W.den : Int) + W.num * (((A.den * A.den) * p0.num.toNat : Nat) : Int)))
         * (((A.den * B.den) * (A.den * B.den) : Nat) : Int)
  simp only [Int.natCast_mul, hto]
  by_cases hPz : P.num = 0
  · rw [hPz] at hIH ⊢
    have hB0 : B.num = 0 := by
      by_cases hbn : B.num = 0
      · exact hbn
      · exfalso
        have hbp : 0 < B.num * B.num := by
          rcases Int.le_total 0 B.num with h | h
          · exact Int.mul_pos (by omega) (by omega)
          · have := Int.mul_pos (show 0 < -B.num by omega) (show 0 < -B.num by omega)
            rw [Int.neg_mul_neg] at this; exact this
        have := Int.mul_pos hbp (Int.mul_pos hdP hdw); omega
    rw [hB0]
    have hnn : 0 ≤ p0.num * p0.num * W.num
                   * ((A.den : Int) * (A.den : Int) * (A.den : Int) * (A.den : Int)
                      * (B.den : Int) * (B.den : Int) * (P.den : Int)) := by
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp0n) (Int.le_of_lt hp0n)) hWn)
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
          (Int.mul_pos (Int.mul_pos ha ha) ha) ha) hb) hb) hdP))
    have hid :
        ((p0.num * (P.den : Int) + 0 * (p0.den : Int))
         * ((A.num * A.num * (p0.den : Int)) * (W.den : Int) + W.num * (((A.den : Int) * (A.den : Int)) * p0.num)))
        * (((A.den : Int) * (B.den : Int)) * ((A.den : Int) * (B.den : Int)))
        - ((A.num * (B.den : Int) + 0 * (A.den : Int)) * (A.num * (B.den : Int) + 0 * (A.den : Int)))
          * (((p0.den : Int) * (P.den : Int)) * ((((A.den : Int) * (A.den : Int)) * p0.num) * (W.den : Int)))
        = p0.num * p0.num * W.num
          * ((A.den : Int) * (A.den : Int) * (A.den : Int) * (A.den : Int)
             * (B.den : Int) * (B.den : Int) * (P.den : Int)) := by grind
    omega
  · -- P.num > 0: multiply difference by P.num > 0 and witness exact sum of squares!
    have hPpos : 0 < P.num := by omega
    let s : Int := P.num * A.num * (p0.den : Int) * (B.den : Int) - p0.num * B.num * (P.den : Int) * (A.den : Int)
    have hs2 : 0 ≤ s * s := by
      rcases Int.le_total 0 s with h | h
      · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (show 0 ≤ -s by omega) (show 0 ≤ -s by omega)
        rw [Int.neg_mul_neg] at this; exact this
    have ht1 : 0 ≤ (s * s) * ((A.den : Int) * (A.den : Int) * (W.den : Int)) :=
      Int.mul_nonneg hs2 (Int.le_of_lt (Int.mul_pos (Int.mul_pos ha ha) hdw))
    have ht2 : 0 ≤ (p0.num * (P.den : Int) + P.num * (p0.den : Int))
                   * (P.num * W.num * ((B.den : Int) * (B.den : Int)) - (B.num * B.num) * ((P.den : Int) * (W.den : Int)))
                   * (p0.num * ((A.den : Int) * (A.den : Int) * (A.den : Int) * (A.den : Int))) := by
      have hp1 : 0 < p0.num * (P.den : Int) + P.num * (p0.den : Int) := by
        have := Int.mul_pos hp0n hdP; have := Int.mul_pos hPpos hdp; omega
      exact Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp1) (by omega))
        (Int.le_of_lt (Int.mul_pos hp0n (Int.mul_pos (Int.mul_pos (Int.mul_pos ha ha) ha) ha)))
    have hident :
        P.num * (((p0.num * (P.den : Int) + P.num * (p0.den : Int))
                  * ((A.num * A.num * (p0.den : Int)) * (W.den : Int) + W.num * (((A.den : Int) * (A.den : Int)) * p0.num)))
                 * (((A.den : Int) * (B.den : Int)) * ((A.den : Int) * (B.den : Int)))
                 - ((A.num * (B.den : Int) + B.num * (A.den : Int)) * (A.num * (B.den : Int) + B.num * (A.den : Int)))
                   * (((p0.den : Int) * (P.den : Int)) * ((((A.den : Int) * (A.den : Int)) * p0.num) * (W.den : Int))))
        = (s * s) * ((A.den : Int) * (A.den : Int) * (W.den : Int))
          + (p0.num * (P.den : Int) + P.num * (p0.den : Int))
            * (P.num * W.num * ((B.den : Int) * (B.den : Int)) - (B.num * B.num) * ((P.den : Int) * (W.den : Int)))
            * (p0.num * ((A.den : Int) * (A.den : Int) * (A.den : Int) * (A.den : Int))) := by
      dsimp only [s]; grind
    -- Since P.num > 0 and P.num * diff >= 0, diff >= 0!
    by_cases hle :
        ((A.num * (B.den : Int) + B.num * (A.den : Int)) * (A.num * (B.den : Int) + B.num * (A.den : Int)))
        * (((p0.den : Int) * (P.den : Int)) * ((((A.den : Int) * (A.den : Int)) * p0.num) * (W.den : Int)))
        ≤ ((p0.num * (P.den : Int) + P.num * (p0.den : Int))
           * ((A.num * A.num * (p0.den : Int)) * (W.den : Int) + W.num * (((A.den : Int) * (A.den : Int)) * p0.num)))
          * (((A.den : Int) * (B.den : Int)) * ((A.den : Int) * (B.den : Int)))
    · exact hle
    · exfalso
      have hneg := Int.mul_pos hPpos (show 0 <
        ((A.num * (B.den : Int) + B.num * (A.den : Int)) * (A.num * (B.den : Int) + B.num * (A.den : Int)))
        * (((p0.den : Int) * (P.den : Int)) * ((((A.den : Int) * (A.den : Int)) * p0.num) * (W.den : Int)))
        - ((p0.num * (P.den : Int) + P.num * (p0.den : Int))
           * ((A.num * A.num * (p0.den : Int)) * (W.den : Int) + W.num * (((A.den : Int) * (A.den : Int)) * p0.num)))
          * (((A.den : Int) * (B.den : Int)) * ((A.den : Int) * (B.den : Int))) by omega)
      grind

/-- THEOREM 5(c) — Arbitrary-Dimension Unnormalized l_1 Cauchy-Schwarz Inequality:
    For ALL equal-length vectors v, p : List Q with strictly positive weights AllPos p:
      (||v||_1)^2 <= (sum p_j) * sum (v_j^2 / p_j). -/
theorem thm5_unnormalized_l1_cauchy_schwarz (v p : List Q)
    (hlen : v.length = p.length) (hp : AllPos p) :
    Q.sq (listL1 v) ≤ listSum p * listWeightedSq v p := by
  induction v generalizing p with
  | nil =>
    cases p with
    | nil => decide
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases p with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hIH := ih ys hlen hp.2
      have hstep := scalar_cs_step (Q.abs x) (listL1 xs) y (listSum ys) (listWeightedSq xs ys)
        hp.1 (listSum_nonneg_of_allPos hp.2) listWeightedSq_nonneg hIH
      unfold listL1 listSum listWeightedSq
      simp only [hp.1, ↓reduceDIte]
      have habs_sq : Q.eqv (Q.sq (Q.abs x)) (Q.sq x) := by
        unfold Q.eqv Q.sq Q.abs
        change ((x.num.natAbs : Int) * (x.num.natAbs : Int)) * ((x.den * x.den : Nat) : Int)
             = (x.num * x.num) * ((x.den * x.den : Nat) : Int)
        have hsq : (x.num.natAbs : Int) * (x.num.natAbs : Int) = x.num * x.num := by
          by_cases h : 0 ≤ x.num
          · have : (x.num.natAbs : Int) = x.num := by omega
            rw [this]
          · have : (x.num.natAbs : Int) = -x.num := by omega
            rw [this, Int.neg_mul_neg]
        rw [hsq]
      have hmul_eq : Q.eqv (Q.sq (Q.abs x) * Q.invPos y hp.1) (Q.sq x * Q.invPos y hp.1) := by
        let a := Q.sq (Q.abs x); let b := Q.sq x; let c := Q.invPos y hp.1
        unfold Q.eqv at habs_sq ⊢
        change (a.num * c.num) * ((b.den * c.den : Nat) : Int) = (b.num * c.num) * ((a.den * c.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have hrhs_eq : Q.eqv ((y + listSum ys) * (Q.sq (Q.abs x) * Q.invPos y hp.1 + listWeightedSq xs ys))
                           ((y + listSum ys) * (Q.sq x * Q.invPos y hp.1 + listWeightedSq xs ys)) := by
        have hadd := Q.add_eqv_congr hmul_eq (Q.eqv_refl (listWeightedSq xs ys))
        let k := y + listSum ys
        let a := Q.sq (Q.abs x) * Q.invPos y hp.1 + listWeightedSq xs ys
        let b := Q.sq x * Q.invPos y hp.1 + listWeightedSq xs ys
        unfold Q.eqv at hadd ⊢
        change (k.num * a.num) * ((k.den * b.den : Nat) : Int) = (k.num * b.num) * ((k.den * a.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact Q.le_of_eqv_right hrhs_eq hstep

/-- Corollary: when sum(p) == 1 and AllPos p, (||v||_1)^2 <= sum(v_j^2 / p_j). -/
theorem thm5_weighted_quad_l1_bound (v p : List Q)
    (hlen : v.length = p.length) (hp : AllPos p) (hsum : Q.eqv (listSum p) Q.one) :
    Q.sq (listL1 v) ≤ listWeightedSq v p := by
  have hcs := thm5_unnormalized_l1_cauchy_schwarz v p hlen hp
  have hr : Q.eqv (listSum p * listWeightedSq v p) (listWeightedSq v p) := by
    let s := listSum p; let w := listWeightedSq v p
    unfold Q.eqv Q.one at hsum; unfold Q.eqv
    change (s.num * w.num) * (w.den : Int) = w.num * ((s.den * w.den : Nat) : Int)
    change s.num * 1 = 1 * (s.den : Int) at hsum
    simp only [Int.natCast_mul]; grind
  exact Q.le_of_eqv_right hr hcs

/-- Shifted weighted-quadratic dual potential phi_r(g) = f*_r + <x_r, g - g_r> + (1/2) sum (g_j - g_{r,j})^2 / p_{r,j}. -/
def phiQuad (xr gr : List Q) (fr_star : Q) (pr : List Q) (g : List Q) : Q :=
  fr_star + listDot xr (listSub g gr) + Q.mk' 1 2 * listWeightedSq (listSub g gr) pr

/-- Exact scalar affine-quadratic convexity identity for phiQuad:
    (1-lam)*(a - r)^2 + lam*(b - r)^2 - ((1-lam)*a + lam*b - r)^2 == lam*(1-lam)*(a - b)^2! -/
private theorem scalar_quad_mix_identity (lam a b r : Q) :
    Q.eqv ((Q.one - lam) * Q.sq (a - r) + lam * Q.sq (b - r) - Q.sq (((Q.one - lam) * a + lam * b) - r))
          (lam * (Q.one - lam) * Q.sq (a - b)) := by
  -- Break into a = u + r, b = v + r style or verify directly via (1-l)a + lb - r == (1-l)(a-r) + l(b-r)!
  have hshift : Q.eqv (((Q.one - lam) * a + lam * b) - r) ((Q.one - lam) * (a - r) + lam * (b - r)) := by
    unfold Q.eqv Q.one
    change (((1 * (lam.den : Int) + (-lam.num) * 1) * a.num * ((lam.den * b.den : Nat) : Int)
             + (lam.num * b.num) * (((1 * lam.den) * a.den : Nat) : Int)) * (r.den : Int)
            + (-r.num) * ((((1 * lam.den) * a.den) * (lam.den * b.den) : Nat) : Int))
           * ((((1 * lam.den) * (a.den * r.den)) * (lam.den * (b.den * r.den)) : Nat) : Int)
         = (((1 * (lam.den : Int) + (-lam.num) * 1) * (a.num * (r.den : Int) + (-r.num) * (a.den : Int))
             * ((lam.den * (b.den * r.den) : Nat) : Int)
             + (lam.num * (b.num * (r.den : Int) + (-r.num) * (b.den : Int)))
             * (((1 * lam.den) * (a.den * r.den) : Nat) : Int))
            * (((((1 * lam.den) * a.den) * (lam.den * b.den)) * r.den : Nat) : Int))
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
  have hsq_congr : ∀ {x y : Q}, Q.eqv x y → Q.eqv (Q.sq x) (Q.sq y) := by
    intro x y h; unfold Q.eqv at h; unfold Q.eqv Q.sq
    change (x.num * x.num) * ((y.den * y.den : Nat) : Int) = (y.num * y.num) * ((x.den * x.den : Nat) : Int)
    simp only [Int.natCast_mul]
    have : (x.num * (y.den : Int)) * (x.num * (y.den : Int)) = (y.num * (x.den : Int)) * (y.num * (x.den : Int)) := by rw [h]
    grind
  have hstep1 : Q.eqv
      ((Q.one - lam) * Q.sq (a - r) + lam * Q.sq (b - r) - Q.sq (((Q.one - lam) * a + lam * b) - r))
      ((Q.one - lam) * Q.sq (a - r) + lam * Q.sq (b - r) - Q.sq ((Q.one - lam) * (a - r) + lam * (b - r))) := by
    have hneg : Q.eqv (-Q.sq (((Q.one - lam) * a + lam * b) - r)) (-Q.sq ((Q.one - lam) * (a - r) + lam * (b - r))) := by
      have hs := hsq_congr hshift
      let x := Q.sq (((Q.one - lam) * a + lam * b) - r)
      let y := Q.sq ((Q.one - lam) * (a - r) + lam * (b - r))
      unfold Q.eqv at hs ⊢; change (-x.num) * (y.den : Int) = (-y.num) * (x.den : Int); grind
    exact Q.add_eqv_congr (Q.eqv_refl _) hneg
  have hstep2 : Q.eqv
      ((Q.one - lam) * Q.sq (a - r) + lam * Q.sq (b - r) - Q.sq ((Q.one - lam) * (a - r) + lam * (b - r)))
      (lam * (Q.one - lam) * Q.sq ((a - r) - (b - r))) := by
    let u := a - r; let v := b - r
    unfold Q.eqv Q.sq Q.one
    change (((1 * (lam.den : Int) + (-lam.num) * 1) * (u.num * u.num) * ((lam.den * (v.den * v.den) : Nat) : Int)
             + (lam.num * (v.num * v.num)) * (((1 * lam.den) * (u.den * u.den) : Nat) : Int))
            * (((((1 * lam.den) * u.den) * (lam.den * v.den)) * (((1 * lam.den) * u.den) * (lam.den * v.den)) : Nat) : Int)
            + (-(((1 * (lam.den : Int) + (-lam.num) * 1) * u.num * ((lam.den * v.den : Nat) : Int)
                  + (lam.num * v.num) * (((1 * lam.den) * u.den : Nat) : Int))
                 * ((1 * (lam.den : Int) + (-lam.num) * 1) * u.num * ((lam.den * v.den : Nat) : Int)
                    + (lam.num * v.num) * (((1 * lam.den) * u.den : Nat) : Int))))
              * ((((1 * lam.den) * (u.den * u.den)) * (lam.den * (v.den * v.den)) : Nat) : Int))
           * (((lam.den * (1 * lam.den)) * ((u.den * v.den) * (u.den * v.den)) : Nat) : Int)
         = (lam.num * (1 * (lam.den : Int) + (-lam.num) * 1)
            * ((u.num * (v.den : Int) + (-v.num) * (u.den : Int)) * (u.num * (v.den : Int) + (-v.num) * (u.den : Int))))
           * (((((1 * lam.den) * (u.den * u.den)) * (lam.den * (v.den * v.den)))
               * ((((1 * lam.den) * u.den) * (lam.den * v.den)) * (((1 * lam.den) * u.den) * (lam.den * v.den))) : Nat) : Int)
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]; grind
  have hdiff_eq : Q.eqv ((a - r) - (b - r)) (a - b) := by
    unfold Q.eqv
    change ((a.num * (r.den : Int) + (-r.num) * (a.den : Int)) * ((b.den * r.den : Nat) : Int)
            + (-(b.num * (r.den : Int) + (-r.num) * (b.den : Int))) * ((a.den * r.den : Nat) : Int))
           * ((a.den * b.den : Nat) : Int)
         = (a.num * (b.den : Int) + (-b.num) * (a.den : Int))
           * (((a.den * r.den) * (b.den * r.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hstep3 : Q.eqv (lam * (Q.one - lam) * Q.sq ((a - r) - (b - r))) (lam * (Q.one - lam) * Q.sq (a - b)) := by
    have hs := hsq_congr hdiff_eq
    let c := lam * (Q.one - lam); let x := Q.sq ((a - r) - (b - r)); let y := Q.sq (a - b)
    unfold Q.eqv at hs ⊢
    change (c.num * x.num) * ((c.den * y.den : Nat) : Int) = (c.num * y.num) * ((c.den * x.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  exact Q.eqv_trans hstep1 (Q.eqv_trans hstep2 hstep3)

/-- Exact linearity of listDot under listMix. -/
private theorem listDot_mix_sub (lam : Q) (x gr u v : List Q)
    (h1 : x.length = gr.length) (h2 : u.length = gr.length) (h3 : v.length = gr.length) :
    Q.eqv (listDot x (listSub (listMix lam u v) gr))
          ((Q.one - lam) * listDot x (listSub u gr) + lam * listDot x (listSub v gr)) := by
  induction x generalizing gr u v with
  | nil =>
    cases gr <;> cases u <;> cases v <;> simp at h1 h2 h3 ⊢
    unfold Q.eqv
    change 0 * ((((Q.one - lam).den * 1) * (lam.den * 1) : Nat) : Int)
         = (((Q.one - lam).num * 0) * ((lam.den * 1 : Nat) : Int) + (lam.num * 0) * (((Q.one - lam).den * 1 : Nat) : Int)) * 1
    grind
  | cons x0 xs ih =>
    cases gr with
    | nil => simp at h1
    | cons r0 rs =>
      cases u with
      | nil => simp at h2
      | cons u0 us =>
        cases v with
        | nil => simp at h3
        | cons v0 vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
          have htail := ih rs us vs h1 h2 h3
          unfold listMix listSub listDot
          have hhead : Q.eqv (x0 * (((Q.one - lam) * u0 + lam * v0) - r0))
                             ((Q.one - lam) * (x0 * (u0 - r0)) + lam * (x0 * (v0 - r0))) := by
            let oml := Q.one - lam
            unfold Q.eqv
            change (x0.num * (((oml.num * u0.num) * ((lam.den * v0.den : Nat) : Int)
                               + (lam.num * v0.num) * ((oml.den * u0.den : Nat) : Int)) * (r0.den : Int)
                              + (-r0.num) * (((oml.den * u0.den) * (lam.den * v0.den) : Nat) : Int)))
                   * (((oml.den * (x0.den * (u0.den * r0.den))) * (lam.den * (x0.den * (v0.den * r0.den))) : Nat) : Int)
                 = ((oml.num * (x0.num * (u0.num * (r0.den : Int) + (-r0.num) * (u0.den : Int))))
                    * ((lam.den * (x0.den * (v0.den * r0.den)) : Nat) : Int)
                    + (lam.num * (x0.num * (v0.num * (r0.den : Int) + (-r0.num) * (v0.den : Int))))
                    * ((oml.den * (x0.den * (u0.den * r0.den)) : Nat) : Int))
                   * ((x0.den * (((oml.den * u0.den) * (lam.den * v0.den)) * r0.den) : Nat) : Int)
            have homl : oml.num * (lam.den : Int) + lam.num * (oml.den : Int) = (oml.den : Int) * (lam.den : Int) := by
              unfold oml Q.one
              change (1 * (lam.den : Int) + (-lam.num) * 1) * (lam.den : Int) + lam.num * ((1 * lam.den : Nat) : Int)
                   = ((1 * lam.den : Nat) : Int) * (lam.den : Int)
              simp only [Nat.one_mul, Int.one_mul, Int.mul_one]; grind
            simp only [Int.natCast_mul]
            grind
          have hcomb := Q.add_eqv_congr hhead htail
          apply Q.eqv_trans hcomb
          let a1 := x0 * (u0 - r0); let a2 := listDot xs (listSub us rs)
          let b1 := x0 * (v0 - r0); let b2 := listDot xs (listSub vs rs)
          let oml := Q.one - lam
          unfold Q.eqv
          change (((oml.num * a1.num) * ((lam.den * b1.den : Nat) : Int) + (lam.num * b1.num) * ((oml.den * a1.den : Nat) : Int))
                  * (((oml.den * a2.den) * (lam.den * b2.den) : Nat) : Int)
                  + ((oml.num * a2.num) * ((lam.den * b2.den : Nat) : Int) + (lam.num * b2.num) * ((oml.den * a2.den : Nat) : Int))
                  * (((oml.den * a1.den) * (lam.den * b1.den) : Nat) : Int))
                 * (((oml.den * (a1.den * a2.den)) * (lam.den * (b1.den * b2.den)) : Nat) : Int)
               = ((oml.num * (a1.num * (a2.den : Int) + a2.num * (a1.den : Int)))
                  * ((lam.den * (b1.den * b2.den) : Nat) : Int)
                  + (lam.num * (b1.num * (b2.den : Int) + b2.num * (b1.den : Int)))
                  * ((oml.den * (a1.den * a2.den) : Nat) : Int))
                 * ((((oml.den * a1.den) * (lam.den * b1.den)) * ((oml.den * a2.den) * (lam.den * b2.den)) : Nat) : Int)
          simp only [Int.natCast_mul]; grind

/-- Exact quadratic-form convexity identity for listWeightedSq under listMix! -/
private theorem listWeightedSq_mix_sub (lam : Q) (gr pr u v : List Q)
    (h1 : pr.length = gr.length) (h2 : u.length = gr.length) (h3 : v.length = gr.length) :
    Q.eqv ((Q.one - lam) * listWeightedSq (listSub u gr) pr
           + lam * listWeightedSq (listSub v gr) pr
           - listWeightedSq (listSub (listMix lam u v) gr) pr)
          (lam * (Q.one - lam) * listWeightedSq (listSub u v) pr) := by
  induction pr generalizing gr u v with
  | nil =>
    cases gr <;> cases u <;> cases v <;> simp at h1 h2 h3 ⊢
    unfold listWeightedSq listSub listMix Q.eqv Q.zero
    change (((Q.one - lam).num * 0 * ((lam.den * 1 : Nat) : Int) + (lam.num * 0) * (((Q.one - lam).den * 1 : Nat) : Int)) * 1
            + (-0) * ((((Q.one - lam).den * 1) * (lam.den * 1) : Nat) : Int))
           * (((lam.den * (Q.one - lam).den) * 1 : Nat) : Int)
         = (lam.num * (Q.one - lam).num * 0)
           * (((((Q.one - lam).den * 1) * (lam.den * 1)) * 1 : Nat) : Int)
    grind
  | cons p0 ps ih =>
    cases gr with
    | nil => simp at h1
    | cons r0 rs =>
      cases u with
      | nil => simp at h2
      | cons u0 us =>
        cases v with
        | nil => simp at h3
        | cons v0 vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
          have htail := ih rs us vs h1 h2 h3
          unfold listMix listSub listWeightedSq
          -- Separate head term + tail term algebraically
          let a1 := if h : Q.zero < p0 then Q.sq (u0 - r0) * Q.invPos p0 h else Q.zero
          let a2 := listWeightedSq (listSub us rs) ps
          let b1 := if h : Q.zero < p0 then Q.sq (v0 - r0) * Q.invPos p0 h else Q.zero
          let b2 := listWeightedSq (listSub vs rs) ps
          let m1 := if h : Q.zero < p0 then Q.sq (((Q.one - lam) * u0 + lam * v0) - r0) * Q.invPos p0 h else Q.zero
          let m2 := listWeightedSq (listSub (listMix lam us vs) rs) ps
          let d1 := if h : Q.zero < p0 then Q.sq (u0 - v0) * Q.invPos p0 h else Q.zero
          let d2 := listWeightedSq (listSub us vs) ps
          have hhead : Q.eqv ((Q.one - lam) * a1 + lam * b1 - m1) (lam * (Q.one - lam) * d1) := by
            unfold a1 b1 m1 d1
            by_cases hp : Q.zero < p0
            · simp only [hp, ↓reduceDIte]
              have hsc := scalar_quad_mix_identity lam u0 v0 r0
              let inv := Q.invPos p0 hp
              let q1 := Q.sq (u0 - r0); let q2 := Q.sq (v0 - r0)
              let q3 := Q.sq (((Q.one - lam) * u0 + lam * v0) - r0); let q4 := Q.sq (u0 - v0)
              let oml := Q.one - lam
              have hdist : Q.eqv ((oml * (q1 * inv) + lam * (q2 * inv)) - (q3 * inv))
                                 (((oml * q1 + lam * q2) - q3) * inv) := by
                unfold Q.eqv
                change (((oml.num * (q1.num * inv.num)) * ((lam.den * (q2.den * inv.den) : Nat) : Int)
                         + (lam.num * (q2.num * inv.num)) * ((oml.den * (q1.den * inv.den) : Nat) : Int))
                        * ((q3.den * inv.den : Nat) : Int)
                        + (-(q3.num * inv.num)) * (((oml.den * (q1.den * inv.den)) * (lam.den * (q2.den * inv.den)) : Nat) : Int))
                       * (((((oml.den * q1.den) * (lam.den * q2.den)) * q3.den) * inv.den : Nat) : Int)
                     = ((((oml.num * q1.num) * ((lam.den * q2.den : Nat) : Int) + (lam.num * q2.num) * ((oml.den * q1.den : Nat) : Int))
                         * (q3.den : Int) + (-q3.num) * (((oml.den * q1.den) * (lam.den * q2.den) : Nat) : Int)) * inv.num)
                       * ((((oml.den * (q1.den * inv.den)) * (lam.den * (q2.den * inv.den))) * (q3.den * inv.den) : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              have hmul : Q.eqv (((oml * q1 + lam * q2) - q3) * inv) ((lam * oml * q4) * inv) := by
                let X := (oml * q1 + lam * q2) - q3; let Y := lam * oml * q4
                unfold Q.eqv at hsc ⊢
                change (X.num * inv.num) * ((Y.den * inv.den : Nat) : Int) = (Y.num * inv.num) * ((X.den * inv.den : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              have hassoc : Q.eqv ((lam * oml * q4) * inv) (lam * oml * (q4 * inv)) := by
                let c := lam * oml
                unfold Q.eqv
                change (c.num * q4.num * inv.num) * ((c.den * (q4.den * inv.den) : Nat) : Int)
                     = (c.num * (q4.num * inv.num)) * (((c.den * q4.den) * inv.den : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              exact Q.eqv_trans hdist (Q.eqv_trans hmul hassoc)
            · simp only [hp, ↓reduceDIte]
              unfold Q.eqv Q.zero
              change (((Q.one - lam).num * 0 * ((lam.den * 1 : Nat) : Int) + (lam.num * 0) * (((Q.one - lam).den * 1 : Nat) : Int)) * 1
                      + (-0) * ((((Q.one - lam).den * 1) * (lam.den * 1) : Nat) : Int))
                     * (((lam.den * (Q.one - lam).den) * 1 : Nat) : Int)
                   = (lam.num * (Q.one - lam).num * 0)
                     * (((((Q.one - lam).den * 1) * (lam.den * 1)) * 1 : Nat) : Int)
              grind
          have hsplit : Q.eqv ((Q.one - lam) * (a1 + a2) + lam * (b1 + b2) - (m1 + m2))
                              (((Q.one - lam) * a1 + lam * b1 - m1) + ((Q.one - lam) * a2 + lam * b2 - m2)) := by
            let oml := Q.one - lam
            unfold Q.eqv
            change (((oml.num * (a1.num * (a2.den : Int) + a2.num * (a1.den : Int))) * ((lam.den * (b1.den * b2.den) : Nat) : Int)
                     + (lam.num * (b1.num * (b2.den : Int) + b2.num * (b1.den : Int))) * ((oml.den * (a1.den * a2.den) : Nat) : Int))
                    * ((m1.den * m2.den : Nat) : Int)
                    + (-(m1.num * (m2.den : Int) + m2.num * (m1.den : Int)))
                      * (((oml.den * (a1.den * a2.den)) * (lam.den * (b1.den * b2.den)) : Nat) : Int))
                   * (((((oml.den * a1.den) * (lam.den * b1.den)) * m1.den) * (((oml.den * a2.den) * (lam.den * b2.den)) * m2.den) : Nat) : Int)
                 = ((((oml.num * a1.num) * ((lam.den * b1.den : Nat) : Int) + (lam.num * b1.num) * ((oml.den * a1.den : Nat) : Int))
                     * (m1.den : Int) + (-m1.num) * (((oml.den * a1.den) * (lam.den * b1.den) : Nat) : Int))
                    * ((((oml.den * a2.den) * (lam.den * b2.den)) * m2.den : Nat) : Int)
                    + (((oml.num * a2.num) * ((lam.den * b2.den : Nat) : Int) + (lam.num * b2.num) * ((oml.den * a2.den : Nat) : Int))
                       * (m2.den : Int) + (-m2.num) * (((oml.den * a2.den) * (lam.den * b2.den) : Nat) : Int))
                    * ((((oml.den * a1.den) * (lam.den * b1.den)) * m1.den : Nat) : Int))
                   * ((((oml.den * (a1.den * a2.den)) * (lam.den * (b1.den * b2.den))) * (m1.den * m2.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          have hdistR : Q.eqv (lam * (Q.one - lam) * d1 + lam * (Q.one - lam) * d2)
                              (lam * (Q.one - lam) * (d1 + d2)) := by
            let c := lam * (Q.one - lam)
            unfold Q.eqv
            change ((c.num * d1.num) * ((c.den * d2.den : Nat) : Int) + (c.num * d2.num) * ((c.den * d1.den : Nat) : Int))
                   * ((c.den * (d1.den * d2.den) : Nat) : Int)
                 = (c.num * (d1.num * (d2.den : Int) + d2.num * (d1.den : Int)))
                   * (((c.den * d1.den) * (c.den * d2.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact Q.eqv_trans hsplit (Q.eqv_trans (Q.add_eqv_congr hhead htail) hdistR)

/-- THEOREM 5(d) — Universal Global 1-Strong Convexity of Every Weighted Quadratic Dual Potential phi_r
    on ALL vectors u, v of dimension d, for EVERY strictly positive probability vector p_r summing to 1! -/
theorem thm5_phiQuad_strongly_convex
    (xr gr pr : List Q) (fr_star : Q)
    (hxlen : xr.length = gr.length) (hplen : pr.length = gr.length)
    (hp_pos : AllPos pr) (hp_sum : Q.eqv (listSum pr) Q.one)
    (lam : Q) (u v : List Q)
    (hulen : u.length = gr.length) (hvlen : v.length = gr.length)
    (hl0 : Q.zero ≤ lam) (hl1 : lam ≤ Q.one) :
    phiQuad xr gr fr_star pr (listMix lam u v)
      ≤ (Q.one - lam) * phiQuad xr gr fr_star pr u + lam * phiQuad xr gr fr_star pr v
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (listL1 (listSub u v)) := by
  have hsub_len : (listSub u v).length = pr.length := by
    have : ∀ (a b : List Q), a.length = b.length → (listSub a b).length = a.length := by
      intro a; induction a with
      | nil => intro b _; rfl
      | cons a0 as iha =>
        intro b h; cases b with
        | nil => simp at h
        | cons b0 bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [listSub, iha bs h]
    rw [this u v (hulen.trans hvlen.symm), hulen, hplen]
  have hcs := thm5_weighted_quad_l1_bound (listSub u v) pr hsub_len hp_pos hp_sum
  have hcoeff_nn : Q.zero ≤ Q.mk' 1 2 * (lam * (Q.one - lam)) :=
    Q.mul_nonneg (show Q.zero ≤ Q.mk' 1 2 by change (0 : Int) * 2 ≤ 1 * 1; omega)
      (Q.mul_nonneg hl0 (Q.sub_nonneg_iff.mpr hl1))
  have hpen := Q.mul_le_mul_of_nonneg_left hcoeff_nn hcs
  -- Exact identity: (1-l)*phiQuad(u) + l*phiQuad(v) - phiQuad(mix) == (1/2)*l*(1-l)*listWeightedSq(u-v, pr)!
  have hdot := listDot_mix_sub lam xr gr u v hxlen hulen hvlen
  have hquad := listWeightedSq_mix_sub lam gr pr u v hplen hulen hvlen
  have hmain_eq : Q.eqv
      ((Q.one - lam) * phiQuad xr gr fr_star pr u + lam * phiQuad xr gr fr_star pr v
       - phiQuad xr gr fr_star pr (listMix lam u v))
      (Q.mk' 1 2 * (lam * (Q.one - lam)) * listWeightedSq (listSub u v) pr) := by
    let oml := Q.one - lam
    let du := listDot xr (listSub u gr); let dv := listDot xr (listSub v gr)
    let dm := listDot xr (listSub (listMix lam u v) gr)
    let qu := listWeightedSq (listSub u gr) pr; let qv := listWeightedSq (listSub v gr) pr
    let qm := listWeightedSq (listSub (listMix lam u v) gr) pr
    let qd := listWeightedSq (listSub u v) pr
    -- Step A: show (1-l)*(f+du) + l*(f+dv) - (f+dm) == 0 using dm == (1-l)*du + l*dv!
    have hlin0 : Q.eqv ((oml * (fr_star + du) + lam * (fr_star + dv)) - (fr_star + dm)) Q.zero := by
      have homl : oml.num * (lam.den : Int) + lam.num * (oml.den : Int) = (oml.den : Int) * (lam.den : Int) := by
        unfold oml Q.one
        change (1 * (lam.den : Int) + (-lam.num) * 1) * (lam.den : Int) + lam.num * ((1 * lam.den : Nat) : Int)
             = ((1 * lam.den : Nat) : Int) * (lam.den : Int)
        simp only [Nat.one_mul, Int.one_mul, Int.mul_one]; grind
      unfold Q.eqv at hdot; unfold Q.eqv Q.zero
      change (((oml.num * (fr_star.num * (du.den : Int) + du.num * (fr_star.den : Int)))
               * ((lam.den * (fr_star.den * dv.den) : Nat) : Int)
               + (lam.num * (fr_star.num * (dv.den : Int) + dv.num * (fr_star.den : Int)))
               * ((oml.den * (fr_star.den * du.den) : Nat) : Int)) * ((fr_star.den * dm.den : Nat) : Int)
              + (-(fr_star.num * (dm.den : Int) + dm.num * (fr_star.den : Int)))
                * (((oml.den * (fr_star.den * du.den)) * (lam.den * (fr_star.den * dv.den)) : Nat) : Int)) * 1
           = 0 * ((((oml.den * (fr_star.den * du.den)) * (lam.den * (fr_star.den * dv.den))) * (fr_star.den * dm.den) : Nat) : Int)
      change dm.num * (((oml.den * du.den) * (lam.den * dv.den) : Nat) : Int)
           = ((oml.num * du.num) * ((lam.den * dv.den : Nat) : Int) + (lam.num * dv.num) * ((oml.den * du.den : Nat) : Int))
             * (dm.den : Int) at hdot
      simp only [Int.natCast_mul] at hdot ⊢; grind
    -- Step B: combine linear part (== 0) and quadratic part (== (1/2)*lam*(1-lam)*qd)!
    have hsplit : Q.eqv
        ((oml * (fr_star + du + Q.mk' 1 2 * qu) + lam * (fr_star + dv + Q.mk' 1 2 * qv))
         - (fr_star + dm + Q.mk' 1 2 * qm))
        (((oml * (fr_star + du) + lam * (fr_star + dv)) - (fr_star + dm))
         + Q.mk' 1 2 * (oml * qu + lam * qv - qm)) := by
      let Lu := fr_star + du; let Lv := fr_star + dv; let Lm := fr_star + dm
      unfold Q.eqv
      change (((oml.num * (Lu.num * ((2 * qu.den : Nat) : Int) + (1 * qu.num) * (Lu.den : Int)))
               * ((lam.den * (Lv.den * (2 * qv.den)) : Nat) : Int)
               + (lam.num * (Lv.num * ((2 * qv.den : Nat) : Int) + (1 * qv.num) * (Lv.den : Int)))
               * ((oml.den * (Lu.den * (2 * qu.den)) : Nat) : Int))
              * ((Lm.den * (2 * qm.den) : Nat) : Int)
              + (-(Lm.num * ((2 * qm.den : Nat) : Int) + (1 * qm.num) * (Lm.den : Int)))
                * (((oml.den * (Lu.den * (2 * qu.den))) * (lam.den * (Lv.den * (2 * qv.den))) : Nat) : Int))
             * (((((oml.den * Lu.den) * (lam.den * Lv.den)) * Lm.den)
                 * (2 * (((oml.den * qu.den) * (lam.den * qv.den)) * qm.den)) : Nat) : Int)
           = ((((oml.num * Lu.num) * ((lam.den * Lv.den : Nat) : Int) + (lam.num * Lv.num) * ((oml.den * Lu.den : Nat) : Int))
               * (Lm.den : Int) + (-Lm.num) * (((oml.den * Lu.den) * (lam.den * Lv.den) : Nat) : Int))
              * ((2 * (((oml.den * qu.den) * (lam.den * qv.den)) * qm.den) : Nat) : Int)
              + (1 * (((oml.num * qu.num) * ((lam.den * qv.den : Nat) : Int) + (lam.num * qv.num) * ((oml.den * qu.den : Nat) : Int))
                      * (qm.den : Int) + (-qm.num) * (((oml.den * qu.den) * (lam.den * qv.den) : Nat) : Int)))
              * ((((oml.den * Lu.den) * (lam.den * Lv.den)) * Lm.den : Nat) : Int))
             * ((((oml.den * (Lu.den * (2 * qu.den))) * (lam.den * (Lv.den * (2 * qv.den))))
                 * (Lm.den * (2 * qm.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hq_scaled : Q.eqv (Q.mk' 1 2 * (oml * qu + lam * qv - qm))
                           (Q.mk' 1 2 * (lam * oml) * qd) := by
      let X := oml * qu + lam * qv - qm
      unfold Q.eqv at hquad ⊢
      change (1 * X.num) * (((2 * (lam.den * oml.den)) * qd.den : Nat) : Int)
           = (1 * (lam.num * oml.num) * qd.num) * ((2 * X.den : Nat) : Int)
      change X.num * (((lam.den * oml.den) * qd.den : Nat) : Int)
           = (lam.num * oml.num * qd.num) * (X.den : Int) at hquad
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl] at hquad ⊢; grind
    have hadd0 : Q.eqv (Q.zero + Q.mk' 1 2 * (lam * oml) * qd) (Q.mk' 1 2 * (lam * oml) * qd) := by
      let R := Q.mk' 1 2 * (lam * oml) * qd
      unfold Q.eqv Q.zero
      change (0 * (R.den : Int) + R.num * 1) * (R.den : Int) = R.num * ((1 * R.den : Nat) : Int)
      simp only [Nat.one_mul]; grind
    exact Q.eqv_trans hsplit (Q.eqv_trans (Q.add_eqv_congr hlin0 hq_scaled) hadd0)
  -- From hpen and hmain_eq: (1/2)*lam*(1-lam)*||u-v||_1^2 <= (1-lam)*phi(u) + lam*phi(v) - phi(mix)
  -- Rearrange to phi(mix) <= (1-lam)*phi(u) + lam*phi(v) - (1/2)*lam*(1-lam)*||u-v||_1^2!
  have hsub_le := Q.le_of_eqv_right (Q.eqv_symm hmain_eq) hpen
  let A := (Q.one - lam) * phiQuad xr gr fr_star pr u + lam * phiQuad xr gr fr_star pr v
  let B := phiQuad xr gr fr_star pr (listMix lam u v)
  let C := Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (listL1 (listSub u v))
  change C.num * ((A.den * B.den : Nat) : Int) ≤ (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (C.den : Int) at hsub_le
  change B.num * ((A.den * C.den : Nat) : Int) ≤ (A.num * (C.den : Int) + (-C.num) * (A.den : Int)) * (B.den : Int)
  simp only [Int.natCast_mul] at hsub_le ⊢; grind

/-- Pointwise maximum of a non-empty list of dual potentials. -/
def phiMaxVal : List Q → Q
  | [] => Q.zero
  | [x] => x
  | x :: xs => Q.max x (phiMaxVal xs)

/-- THEOREM 5(e) — Universal Preservation of 1-Strong Convexity under Pointwise Maximum:
    If every dual potential in a non-empty list satisfies the 1-strong convexity inequality at (lam, u, v),
    then their pointwise maximum phiMaxVal also satisfies the exact same 1-strong convexity inequality! -/
theorem thm5_phiMax_strongly_convex_pointwise (lam pen : Q)
    (hl0 : Q.zero ≤ lam) (hl1 : lam ≤ Q.one)
    (ms us vs : List Q) (hne : ms ≠ [])
    (hlu : ms.length = us.length) (hlv : ms.length = vs.length)
    (hall : ∀ i (hm : i < ms.length) (hu : i < us.length) (hv : i < vs.length),
      ms[i]'hm ≤ (Q.one - lam) * (us[i]'hu) + lam * (vs[i]'hv) - pen) :
    phiMaxVal ms ≤ (Q.one - lam) * phiMaxVal us + lam * phiMaxVal vs - pen := by
  have homl : Q.zero ≤ Q.one - lam := Q.sub_nonneg_iff.mpr hl1
  -- Prove for every element m_i in ms, m_i <= RHS, then lift to phiMaxVal ms!
  have hle_max : ∀ (l : List Q) (i : Nat) (hi : i < l.length), l[i]'hi ≤ phiMaxVal l := by
    intro l; induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      cases xs with
      | nil =>
        intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; exact Q.le_refl x
      | cons y ys =>
        intro i hi
        cases i with
        | zero => exact Q.le_max_left x (phiMaxVal (y :: ys))
        | succ j =>
          have hj : j < (y :: ys).length := by simp at hi; omega
          exact Q.le_trans (ih j hj) (Q.le_max_right x (phiMaxVal (y :: ys)))
  have hmax_le : ∀ (l : List Q) (B : Q), l ≠ [] → (∀ i (hi : i < l.length), l[i]'hi ≤ B) → phiMaxVal l ≤ B := by
    intro l; induction l with
    | nil => intro _ hne _; exact absurd rfl hne
    | cons x xs ih =>
      intro B _ h
      cases xs with
      | nil => exact h 0 (by simp)
      | cons y ys =>
        apply Q.max_le (h 0 (by simp))
        apply ih B (by simp)
        intro j hj
        exact h (j + 1) (by simp at hj ⊢; omega)
  apply hmax_le ms _ hne
  intro i hi
  have hu : i < us.length := by omega
  have hv : i < vs.length := by omega
  have h1 := hall i hi hu hv
  have h2 := Q.mul_le_mul_of_nonneg_left homl (hle_max us i hu)
  have h3 := Q.mul_le_mul_of_nonneg_left hl0 (hle_max vs i hv)
  exact Q.le_trans h1 (Q.add_le_add (Q.add_le_add h2 h3) (Q.le_refl _))

/-- Global affine lower support of each phi_r: since weighted squared term >= 0,
    for ALL g : List Q, f*_r + <x_r, g - g_r> <= phiQuad x_r g_r f*_r p_r g! -/
theorem phiQuad_ge_affine (xr gr pr : List Q) (fr_star : Q) (g : List Q) :
    fr_star + listDot xr (listSub g gr) ≤ phiQuad xr gr fr_star pr g := by
  unfold phiQuad
  have hnn := Q.mul_nonneg (show Q.zero ≤ Q.mk' 1 2 by decide) (listWeightedSq_nonneg (v := listSub g gr) (p := pr))
  have h0 : ∀ a : Q, Q.eqv a (a + Q.zero) := fun a => by
    unfold Q.eqv Q.zero; change a.num * ((a.den * 1 : Nat) : Int) = (a.num * 1 + 0 * (a.den : Int)) * (a.den : Int)
    simp only [Nat.mul_one]; grind
  exact Q.le_of_eqv_left (h0 _) (Q.add_le_add (Q.le_refl _) hnn)

/-! ### Part 4: Certified Multi-Step Dual-Max Witness Structure & Universal Soundness Bridge -/

/-- Exact rational certificate for an N-step convex l_inf-Steepest Descent (SignGD-SD) /
    Spectral Muon-SD C^{1,1} dual-max witness in dimension d = N + 1. -/
structure DualMaxCert where
  steps   : Nat
  dim     : Nat
  alpha   : Q
  gs      : List (List Q)  -- length steps+1: g*, g_0, ..., g_{N-1}
  ps      : List (List Q)  -- length steps+1: positive probability weights summing to 1
  fstar   : List Q         -- length steps+1: dual values f*_r (f*_0 = 0)
  gn_test : List Q         -- length dim: test gradient g_test at final iterate x_N
  fn_lb   : Q              -- certified rational lower bound on f(x_N)

/-- Exact rational steepest-descent trajectory reconstruction from gs and alpha:
    x* = (0,...,0), x_0 = (1,...,1),
    x_{k+1}[j] = x_k[j] - alpha*||g_k||_1 (if j <= k) else x_k[j] + alpha*||g_k||_1. -/
def buildTrajectoryStep (alpha : Q) (k : Nat) (xk gk : List Q) : List Q :=
  let step := alpha * listL1 gk
  let rec go (j : Nat) : List Q → List Q
    | [] => []
    | v :: vs => (if j ≤ k then v - step else v + step) :: go (j + 1) vs
  go 0 xk

def buildTrajectoryAux (alpha : Q) : Nat → List Q → List (List Q) → List (List Q)
  | _, xk, [] => [xk]
  | k, xk, gk :: grest =>
      let xnext := buildTrajectoryStep alpha k xk gk
      xk :: buildTrajectoryAux alpha (k + 1) xnext grest

def buildTrajectory (d : Nat) (alpha : Q) (gs : List (List Q)) : List (List Q) :=
  let xstar := List.replicate d Q.zero
  let x0 := List.replicate d Q.one
  match gs with
  | [] => [xstar]
  | _ :: grest => xstar :: buildTrajectoryAux alpha 0 x0 grest

/-- Evaluate the dual-max function phi(g) = max_{0 <= r <= N} phi_r(g) for a certificate. -/
def evalDualMaxList (xs gs ps : List (List Q)) (fstar : List Q) (g : List Q) : List Q :=
  match xs, gs, ps, fstar with
  | xr :: xrs, gr :: grs, pr :: prs, fr :: frs =>
      phiQuad xr gr fr pr g :: evalDualMaxList xrs grs prs frs g
  | _, _, _, _ => []

def evalDualMax (cert : DualMaxCert) (g : List Q) : Q :=
  let xs := buildTrajectory cert.dim cert.alpha cert.gs
  phiMaxVal (evalDualMaxList xs cert.gs cert.ps cert.fstar g)

/-- Executable rational checker for DualMaxCert (bridged below by universal `*_sound` theorem!). -/
def checkDualMaxCert (cert : DualMaxCert) : Bool :=
  let m := cert.steps + 1
  let d := cert.dim
  let xs := buildTrajectory d cert.alpha cert.gs
  let hlen := decide (cert.gs.length = m ∧ cert.ps.length = m ∧ cert.fstar.length = m
                      ∧ xs.length = m + 1 ∧ cert.gn_test.length = d ∧ d = m)
  let hdims := cert.gs.all (fun g => decide (g.length = d))
            && cert.ps.all (fun p => decide (p.length = d) && allPosBool p && decide (Q.eqv (listSum p) Q.one))
            && xs.all (fun x => decide (x.length = d))
  -- Check g* == 0 and f* == 0
  let hstar := match cert.gs, cert.fstar with
    | g0 :: _, f0 :: _ => g0.all (fun v => decide (Q.eqv v Q.zero)) && decide (Q.eqv f0 Q.zero)
    | _, _ => false
  -- Check STRICT nonzero steepest-descent sign consistency (zero tie-breaking under sign(0)=0 / msign(0)=0!):
  -- g_{k+1}[j] > 0 strictly for j <= k and g_{k+1}[j] < 0 strictly for j > k
  let hsigns := (List.range cert.steps).all (fun k =>
    match cert.gs[k + 1]? with
    | none => false
    | some gk => (List.range d).all (fun j =>
        match gk[j]? with
        | none => false
        | some v => if j ≤ k then decide (Q.zero < v) else decide (v < Q.zero)))
  -- Check all m*m pairwise interpolation inequalities phi_r(g_i) <= f*_i
  let hinterp := (List.range m).all (fun r =>
    (List.range m).all (fun i =>
      match xs[r]?, cert.gs[r]?, cert.ps[r]?, cert.fstar[r]?, cert.gs[i]?, cert.fstar[i]? with
      | some xr, some gr, some pr, some fr, some gi, some fi =>
          decide (phiQuad xr gr fr pr gi ≤ fi)
      | _, _, _, _, _, _ => false))
  -- Check exact Fenchel conjugate lower bound at x_N and gn_test
  let hlb := match xs[m]? with
    | none => false
    | some xN => decide (cert.fn_lb ≤ listDot xN cert.gn_test - evalDualMax cert cert.gn_test)
  hlen && hdims && hstar && hsigns && hinterp && hlb

private theorem evalDualMaxList_length (xs gs ps : List (List Q)) (fstar : List Q) (g : List Q)
    (h1 : xs.length ≥ gs.length) (h2 : ps.length = gs.length) (h3 : fstar.length = gs.length) :
    (evalDualMaxList xs gs ps fstar g).length = gs.length := by
  induction gs generalizing xs ps fstar with
  | nil => cases xs <;> cases ps <;> cases fstar <;> rfl
  | cons gr grs ih =>
    cases xs with
    | nil => simp at h1
    | cons xr xrs =>
      cases ps with
      | nil => simp at h2
      | cons pr prs =>
        cases fstar with
        | nil => simp at h3
        | cons fr frs =>
          simp only [List.length_cons] at h1 h2 h3
          unfold evalDualMaxList
          simp only [List.length_cons, ih xrs prs frs (by omega) (by omega) (by omega)]

private theorem evalDualMaxList_getElem (xs gs ps : List (List Q)) (fstar : List Q) (g : List Q)
    (i : Nat) (hxs : i < xs.length) (hgs : i < gs.length) (hps : i < ps.length) (hf : i < fstar.length)
    (hi : i < (evalDualMaxList xs gs ps fstar g).length) :
    (evalDualMaxList xs gs ps fstar g)[i]'hi = phiQuad (xs[i]'hxs) (gs[i]'hgs) (fstar[i]'hf) (ps[i]'hps) g := by
  induction gs generalizing xs ps fstar i with
  | nil => simp at hgs
  | cons gr grs ih =>
    cases xs with
    | nil => simp at hxs
    | cons xr xrs =>
      cases ps with
      | nil => simp at hps
      | cons pr prs =>
        cases fstar with
        | nil => simp at hf
        | cons fr frs =>
          cases i with
          | zero => rfl
          | succ j =>
            unfold evalDualMaxList
            exact ih xrs prs frs j (by simp at hxs; omega) (by simp at hgs; omega)
              (by simp at hps; omega) (by simp at hf; omega) (by simp [evalDualMaxList] at hi; omega)

/-- THEOREM 5(f) — UNIVERSAL SOUNDNESS BRIDGE for `checkDualMaxCert`:
    Whenever `checkDualMaxCert cert = true`, the dual-max function `phi := evalDualMax cert`
    genuinely satisfies ALL FIVE properties on ALL length-d vectors:
      1. Global 1-strong convexity of `phi` w.r.t. l_1 on Q^d (so f = phi* in F_{0,1}(R^d, l_inf)!);
      2. Exact dual interpolation `phi(g_i) <= f*_i` and global affine support
         `forall g, f*_r + <x_r, g - g_r> <= phi(g)` (hence `phi(g_i) == f*_i` and `x_i in dphi(g_i)`!);
      3. Exact upper interpolation `phi(g_i) <= f*_i` for every i <= steps;
      4. Exact Fenchel conjugate lower bound `cert.fn_lb <= <x_N, gn_test> - phi(gn_test)`;
      5. STRICT NONZERO steepest-descent sign consistency (`g_{k,j} > 0` for `j <= k` and
         `g_{k,j} < 0` for `j > k`), eliminating ALL tie-breaking ambiguity under standard
         SignGD (`sign(0) = 0`) and full-rank invertible Spectral Muon (`msign(0) = 0`)! -/
theorem thm5_checkDualMaxCert_sound (cert : DualMaxCert) :
    checkDualMaxCert cert = true →
    let xs := buildTrajectory cert.dim cert.alpha cert.gs
    -- (1) Global 1-strong convexity of phi = evalDualMax cert w.r.t. l_1 on all length-d vectors
    (∀ (lam : Q) (u v : List Q),
      u.length = cert.dim → v.length = cert.dim → Q.zero ≤ lam → lam ≤ Q.one →
      evalDualMax cert (listMix lam u v)
        ≤ (Q.one - lam) * evalDualMax cert u + lam * evalDualMax cert v
          - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (listL1 (listSub u v)))
    -- (2) Global affine lower support x_r in dphi(g_r) for every r <= steps
    ∧ (∀ (r : Nat) (_hr : r < cert.steps + 1) (hxs : r < xs.length) (hgs : r < cert.gs.length) (hf : r < cert.fstar.length) (g : List Q),
        (cert.fstar[r]'hf) + listDot (xs[r]'hxs) (listSub g (cert.gs[r]'hgs)) ≤ evalDualMax cert g)
    -- (3) Exact upper interpolation phi(g_i) <= f*_i for every i <= steps
    ∧ (∀ (i : Nat) (_hi : i < cert.steps + 1) (hgs : i < cert.gs.length) (hf : i < cert.fstar.length),
        evalDualMax cert (cert.gs[i]'hgs) ≤ cert.fstar[i]'hf)
    -- (4) Exact Fenchel conjugate lower bound at final iterate x_N
    ∧ (∀ (hN : cert.steps + 1 < xs.length),
        cert.fn_lb ≤ listDot (xs[cert.steps + 1]'hN) cert.gn_test - evalDualMax cert cert.gn_test)
    -- (5) STRICT nonzero gradient signs at every step k < steps and coordinate j < dim (zero tie-breaking!)
    ∧ (∀ (k j : Nat) (_hk : k < cert.steps) (_hj : j < cert.dim)
          (hgk : k + 1 < cert.gs.length) (hgj : j < (cert.gs[k + 1]'hgk).length),
        if j ≤ k then Q.zero < (cert.gs[k + 1]'hgk)[j]'hgj
        else (cert.gs[k + 1]'hgk)[j]'hgj < Q.zero) := by
  intro hcheck
  unfold checkDualMaxCert at hcheck
  dsimp only at hcheck
  -- Unpack boolean conjunctions
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hlenB, ⟨⟨hgsDim, hpsDim⟩, hxsDim⟩⟩, _hstar⟩, hsigns⟩, hinterp⟩, hlb⟩
  have ⟨hglen, hplen, hflen, hxslen, _hgntlen, _hdm⟩ := of_decide_eq_true hlenB
  let xs := buildTrajectory cert.dim cert.alpha cert.gs
  have hxslen' : xs.length = cert.steps + 1 + 1 := hxslen
  have hgs_all : ∀ r (hr : r < cert.gs.length), (cert.gs[r]'hr).length = cert.dim := by
    intro r hr
    have hmem := List.all_eq_true.mp hgsDim (cert.gs[r]'hr) (List.getElem_mem hr)
    exact of_decide_eq_true hmem
  have hxs_all : ∀ r (hr : r < xs.length), (xs[r]'hr).length = cert.dim := by
    intro r hr
    have hmem := List.all_eq_true.mp hxsDim (xs[r]'hr) (List.getElem_mem hr)
    exact of_decide_eq_true hmem
  have hps_all : ∀ r (hr : r < cert.ps.length),
      (cert.ps[r]'hr).length = cert.dim ∧ AllPos (cert.ps[r]'hr) ∧ Q.eqv (listSum (cert.ps[r]'hr)) Q.one := by
    intro r hr
    have hmem := List.all_eq_true.mp hpsDim (cert.ps[r]'hr) (List.getElem_mem hr)
    simp only [Bool.and_eq_true] at hmem
    exact ⟨of_decide_eq_true hmem.1.1, allPos_of_bool hmem.1.2, of_decide_eq_true hmem.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Global 1-strong convexity of evalDualMax cert
    intro lam u v hulen hvlen hl0 hl1
    unfold evalDualMax
    have hm_len : (evalDualMaxList xs cert.gs cert.ps cert.fstar (listMix lam u v)).length = cert.steps + 1 := by
      rw [evalDualMaxList_length xs cert.gs cert.ps cert.fstar _ (by omega) (by omega) (by omega), hglen]
    have hu_len : (evalDualMaxList xs cert.gs cert.ps cert.fstar u).length = cert.steps + 1 := by
      rw [evalDualMaxList_length xs cert.gs cert.ps cert.fstar _ (by omega) (by omega) (by omega), hglen]
    have hv_len : (evalDualMaxList xs cert.gs cert.ps cert.fstar v).length = cert.steps + 1 := by
      rw [evalDualMaxList_length xs cert.gs cert.ps cert.fstar _ (by omega) (by omega) (by omega), hglen]
    have hne : evalDualMaxList xs cert.gs cert.ps cert.fstar (listMix lam u v) ≠ [] := by
      intro h; rw [h] at hm_len; simp at hm_len
    apply thm5_phiMax_strongly_convex_pointwise lam (Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (listL1 (listSub u v)))
      hl0 hl1 _ _ _ hne (hm_len.trans hu_len.symm) (hm_len.trans hv_len.symm)
    intro r hr_m hr_u hr_v
    have hr : r < cert.steps + 1 := by omega
    have hxr : r < xs.length := by omega
    have hgr : r < cert.gs.length := by omega
    have hpr : r < cert.ps.length := by omega
    have hfr : r < cert.fstar.length := by omega
    rw [evalDualMaxList_getElem xs cert.gs cert.ps cert.fstar _ r hxr hgr hpr hfr hr_m,
        evalDualMaxList_getElem xs cert.gs cert.ps cert.fstar _ r hxr hgr hpr hfr hr_u,
        evalDualMaxList_getElem xs cert.gs cert.ps cert.fstar _ r hxr hgr hpr hfr hr_v]
    have ⟨hp_len, hp_pos, hp_sum⟩ := hps_all r hpr
    exact thm5_phiQuad_strongly_convex (xs[r]'hxr) (cert.gs[r]'hgr) (cert.ps[r]'hpr) (cert.fstar[r]'hfr)
      ((hxs_all r hxr).trans (hgs_all r hgr).symm)
      (hp_len.trans (hgs_all r hgr).symm) hp_pos hp_sum lam u v
      (hulen.trans (hgs_all r hgr).symm) (hvlen.trans (hgs_all r hgr).symm) hl0 hl1
  · -- (2) Global affine lower support
    intro r hr hxs hgs hf g
    unfold evalDualMax
    have hpr : r < cert.ps.length := by omega
    have hlen_l : (evalDualMaxList xs cert.gs cert.ps cert.fstar g).length = cert.steps + 1 := by
      rw [evalDualMaxList_length xs cert.gs cert.ps cert.fstar _ (by omega) (by omega) (by omega), hglen]
    have hri : r < (evalDualMaxList xs cert.gs cert.ps cert.fstar g).length := by omega
    have hle_max : ∀ (l : List Q) (i : Nat) (hi : i < l.length), l[i]'hi ≤ phiMaxVal l := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons x xs' ih =>
        cases xs' with
        | nil =>
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact Q.le_refl x
        | cons y ys =>
          intro i hi; cases i with
          | zero => exact Q.le_max_left x _
          | succ j => exact Q.le_trans (ih j (by simp at hi; omega)) (Q.le_max_right x _)
    have h1 := phiQuad_ge_affine (xs[r]'hxs) (cert.gs[r]'hgs) (cert.ps[r]'hpr) (cert.fstar[r]'hf) g
    have h2 := hle_max (evalDualMaxList xs cert.gs cert.ps cert.fstar g) r hri
    rw [evalDualMaxList_getElem xs cert.gs cert.ps cert.fstar g r hxs hgs hpr hf hri] at h2
    exact Q.le_trans h1 h2
  · -- (3) Exact upper interpolation phi(g_i) <= f*_i
    intro i hi hgs hf
    unfold evalDualMax
    have hlen_l : (evalDualMaxList xs cert.gs cert.ps cert.fstar (cert.gs[i]'hgs)).length = cert.steps + 1 := by
      rw [evalDualMaxList_length xs cert.gs cert.ps cert.fstar _ (by omega) (by omega) (by omega), hglen]
    have hne : evalDualMaxList xs cert.gs cert.ps cert.fstar (cert.gs[i]'hgs) ≠ [] := by
      intro h; rw [h] at hlen_l; simp at hlen_l
    have hmax_le : ∀ (l : List Q) (B : Q), l ≠ [] → (∀ r (hr : r < l.length), l[r]'hr ≤ B) → phiMaxVal l ≤ B := by
      intro l; induction l with
      | nil => intro _ hne _; exact absurd rfl hne
      | cons x xs' ih =>
        intro B _ h; cases xs' with
        | nil => exact h 0 (by simp)
        | cons y ys =>
          apply Q.max_le (h 0 (by simp))
          exact ih B (by simp) (fun j hj => h (j + 1) (by simp at hj ⊢; omega))
    apply hmax_le _ _ hne
    intro r hr_l
    have hr : r < cert.steps + 1 := by omega
    have hxr : r < xs.length := by omega
    have hgr : r < cert.gs.length := by omega
    have hpr : r < cert.ps.length := by omega
    have hfr : r < cert.fstar.length := by omega
    rw [evalDualMaxList_getElem xs cert.gs cert.ps cert.fstar _ r hxr hgr hpr hfr hr_l]
    have hrow := List.all_eq_true.mp hinterp r (List.mem_range.mpr hr)
    have hcell := List.all_eq_true.mp hrow i (List.mem_range.mpr hi)
    have h1 : xs[r]? = some (xs[r]'hxr) := List.getElem?_eq_getElem hxr
    have h2 : cert.gs[r]? = some (cert.gs[r]'hgr) := List.getElem?_eq_getElem hgr
    have h3 : cert.ps[r]? = some (cert.ps[r]'hpr) := List.getElem?_eq_getElem hpr
    have h4 : cert.fstar[r]? = some (cert.fstar[r]'hfr) := List.getElem?_eq_getElem hfr
    have h5 : cert.gs[i]? = some (cert.gs[i]'hgs) := List.getElem?_eq_getElem hgs
    have h6 : cert.fstar[i]? = some (cert.fstar[i]'hf) := List.getElem?_eq_getElem hf
    rw [h1, h2, h3, h4, h5, h6] at hcell
    exact of_decide_eq_true hcell
  · -- (4) Exact Fenchel conjugate lower bound at final iterate x_N
    intro hN
    have hget : xs[cert.steps + 1]? = some (xs[cert.steps + 1]'hN) := List.getElem?_eq_getElem hN
    rw [hget] at hlb
    exact of_decide_eq_true hlb
  · -- (5) STRICT nonzero gradient signs at every step k < steps and coordinate j < dim
    intro k j hk hj hgk hgj
    have hrow := List.all_eq_true.mp hsigns k (List.mem_range.mpr hk)
    have hgetk : cert.gs[k + 1]? = some (cert.gs[k + 1]'hgk) := List.getElem?_eq_getElem hgk
    rw [hgetk] at hrow
    have hcell := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
    have hgetj : (cert.gs[k + 1]'hgk)[j]? = some ((cert.gs[k + 1]'hgk)[j]'hgj) := List.getElem?_eq_getElem hgj
    rw [hgetj] at hcell
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte] at hcell ⊢; exact of_decide_eq_true hcell
    · simp only [hjk, ↓reduceIte] at hcell ⊢; exact of_decide_eq_true hcell

/-! ### Part 5: Exact Certified STRICT-SIGN Instantiations (N = 1..6, alpha = 1 and N = 1, alpha = 3/2) -/

/-- Exact rational strict-sign certificate: N = 1, alpha = 1 (f(x_1) >= 0.23233353 > 1/6, 1.3940x, ZERO tie-breaking!). -/
def cert_n1_a1 : DualMaxCert :=
  { steps := 1, dim := 2, alpha := Q.one
  , gs := [[0, 0], [Q.mk' 7 15, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 20 23, Q.mk' 3 23], [Q.mk' 1 2, Q.mk' 1 2]]
  , fstar := [0, Q.mk' 2254000000069 18000000000000]
  , gn_test := [Q.mk' 61 250, Q.mk' 223 1000]
  , fn_lb := Q.mk' 1394001197971 6000000000000 }

/-- Exact rational strict-sign certificate: N = 1, alpha = 3/2 (f(x_1) >= 0.25820261 > 2*(1/8), 2.0656x, ZERO tie-breaking!). -/
def cert_n1_a32 : DualMaxCert :=
  { steps := 1, dim := 2, alpha := Q.mk' 3 2
  , gs := [[0, 0], [Q.mk' 107 200, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 169 200, Q.mk' 31 200], [Q.mk' 123 200, Q.mk' 77 200]]
  , fstar := [0, Q.mk' 8872975000169 52390000000000]
  , gn_test := [Q.mk' 6 125, Q.mk' 151 500]
  , fn_lb := Q.mk' 9151174399583921 35441835000000000 }

/-- Exact rational strict-sign certificate: N = 2, alpha = 1 (f(x_2) >= 0.16245762 > 1/10, 1.6246x, ZERO tie-breaking!). -/
def cert_n2_a1 : DualMaxCert :=
  { steps := 2, dim := 3, alpha := Q.one
  , gs := [[0, 0, 0], [Q.mk' 403 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 41 250, Q.mk' 119 1000, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 37 50, Q.mk' 179 1000, Q.mk' 81 1000],
           [Q.mk' 153 250, Q.mk' 331 1000, Q.mk' 57 1000],
           [Q.mk' 11 20, Q.mk' 73 250, Q.mk' 79 500]]
  , fstar := [0, Q.mk' 5886920227981 53646300000000, Q.mk' 348934298580251611 6037354602000000000]
  , gn_test := [Q.mk' 9 250, Q.mk' 73 1000, Q.mk' 67 1000]
  , fn_lb := Q.mk' 7777489223963281114409669 47873957985884250000000000 }

/-- Exact rational strict-sign certificate: N = 3, alpha = 1 (f(x_3) >= 0.12780353 > 1/14, 1.7892x, ZERO tie-breaking!). -/
def cert_n3_a1 : DualMaxCert :=
  { steps := 3, dim := 4, alpha := Q.one
  , gs := [[0, 0, 0, 0],
           [Q.mk' 371 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 37 250, Q.mk' 51 500, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 11 125, Q.mk' 61 1000, Q.mk' 49 1000, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 13 20, Q.mk' 21 100, Q.mk' 23 250, Q.mk' 6 125],
           [Q.mk' 77 125, Q.mk' 323 1000, Q.mk' 6 125, Q.mk' 13 1000],
           [Q.mk' 137 250, Q.mk' 141 500, Q.mk' 37 250, Q.mk' 11 500],
           [Q.mk' 49 100, Q.mk' 251 1000, Q.mk' 17 100, Q.mk' 89 1000]]
  , fstar := [0, Q.mk' 106368964818317 1004640000000000,
              Q.mk' 1672551168637 40185600000000,
              Q.mk' 174887242812710968439 5983711188000000000000]
  , gn_test := [Q.mk' 1 2000, Q.mk' 1 25, Q.mk' 1 25, Q.mk' 31 1000]
  , fn_lb := Q.mk' 290419732314533257274461823 2272392111888444000000000000 }

/-- Exact rational strict-sign certificate: N = 4, alpha = 1 (f(x_4) >= 0.10490354 > 1/18, 1.8883x, ZERO tie-breaking!). -/
def cert_n4_a1 : DualMaxCert :=
  { steps := 4, dim := 5, alpha := Q.one
  , gs := [[0, 0, 0, 0, 0],
           [Q.mk' 89 250, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 141 1000, Q.mk' 12 125, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 21 250, Q.mk' 57 1000, Q.mk' 23 500, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 59 1000, Q.mk' 1 25, Q.mk' 4 125, Q.mk' 27 1000, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 611 1000, Q.mk' 219 1000, Q.mk' 97 1000, Q.mk' 6 125, Q.mk' 1 40],
           [Q.mk' 129 200, Q.mk' 277 1000, Q.mk' 59 1000, Q.mk' 7 500, Q.mk' 1 200],
           [Q.mk' 543 1000, Q.mk' 37 125, Q.mk' 127 1000, Q.mk' 27 1000, Q.mk' 7 1000],
           [Q.mk' 471 1000, Q.mk' 32 125, Q.mk' 9 50, Q.mk' 77 1000, Q.mk' 2 125],
           [Q.mk' 17 40, Q.mk' 29 125, Q.mk' 163 1000, Q.mk' 63 500, Q.mk' 27 500]]
  , fstar := [0, Q.mk' 767324497215413537047 7397747292000000000000,
              Q.mk' 8242866007858669 220927200000000000,
              Q.mk' 250235574315833843 10383578400000000000,
              Q.mk' 41647067919708405836053 1882906189164000000000000]
  , gn_test := [Q.mk' (-1) 1000, Q.mk' 11 500, Q.mk' 13 500, Q.mk' 3 125, Q.mk' 17 1000]
  , fn_lb := Q.mk' 15872792865026705750174949089 151308458455029876000000000000 }

/-- Exact rational strict-sign certificate: N = 5, alpha = 1 (f(x_5) >= 0.08835844 > 1/22, 1.9439x, ZERO tie-breaking!). -/
def cert_n5_a1 : DualMaxCert :=
  { steps := 5, dim := 6, alpha := Q.one
  , gs := [[0, 0, 0, 0, 0, 0],
           [Q.mk' 351 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 67 500, Q.mk' 89 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 39 500, Q.mk' 13 250, Q.mk' 41 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 27 500, Q.mk' 9 250, Q.mk' 7 250, Q.mk' 3 125, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 1 25, Q.mk' 27 1000, Q.mk' 21 1000, Q.mk' 9 500, Q.mk' 2 125, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 69 125, Q.mk' 28 125, Q.mk' 27 250, Q.mk' 29 500, Q.mk' 7 200, Q.mk' 23 1000],
           [Q.mk' 16 25, Q.mk' 27 100, Q.mk' 6 125, Q.mk' 17 1000, Q.mk' 13 1000, Q.mk' 3 250],
           [Q.mk' 561 1000, Q.mk' 71 250, Q.mk' 3 25, Q.mk' 21 1000, Q.mk' 1 125, Q.mk' 3 500],
           [Q.mk' 62 125, Q.mk' 249 1000, Q.mk' 167 1000, Q.mk' 71 1000, Q.mk' 3 250, Q.mk' 1 200],
           [Q.mk' 451 1000, Q.mk' 113 500, Q.mk' 19 125, Q.mk' 57 500, Q.mk' 6 125, Q.mk' 9 1000],
           [Q.mk' 421 1000, Q.mk' 211 1000, Q.mk' 141 1000, Q.mk' 53 500, Q.mk' 17 200, Q.mk' 9 250]]
  , fstar := [0, Q.mk' 4501764542077813 40340160000000000,
              Q.mk' 1414053235374517 40340160000000000,
              Q.mk' 6961916087509 360180000000000,
              Q.mk' 8905915022707 630315000000000,
              Q.mk' 7603306774110730913707 549419670549000000000000]
  , gn_test := [Q.mk' (-3) 500, Q.mk' 13 1000, Q.mk' 2 125, Q.mk' 2 125, Q.mk' 3 200, Q.mk' 1 100]
  , fn_lb := Q.mk' 11138730105781 126063000000000 }

/-- Exact rational strict-sign certificate: N = 6, alpha = 1 (f(x_6) >= 0.07837804 > 2.0378*(1/26), ZERO tie-breaking!). -/
def cert_n6_a1 : DualMaxCert :=
  { steps := 6, dim := 7, alpha := Q.one
  , gs := [[0, 0, 0, 0, 0, 0, 0],
           [Q.mk' 71 200, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 67 500, Q.mk' 11 125, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 77 1000, Q.mk' 51 1000, Q.mk' 1 25, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 53 1000, Q.mk' 7 200, Q.mk' 27 1000, Q.mk' 23 1000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 39 1000, Q.mk' 13 500, Q.mk' 1 50, Q.mk' 17 1000, Q.mk' 3 200, Q.mk' (-1) 1000000, Q.mk' (-1) 1000000],
           [Q.mk' 3 100, Q.mk' 1 50, Q.mk' 3 200, Q.mk' 13 1000, Q.mk' 3 250, Q.mk' 11 1000, Q.mk' (-1) 1000000]]
  , ps := [[Q.mk' 527 1000, Q.mk' 27 125, Q.mk' 14 125, Q.mk' 8 125, Q.mk' 39 1000, Q.mk' 1 40, Q.mk' 17 1000],
           [Q.mk' 337 500, Q.mk' 29 125, Q.mk' 57 1000, Q.mk' 17 1000, Q.mk' 1 125, Q.mk' 3 500, Q.mk' 3 500],
           [Q.mk' 279 500, Q.mk' 299 1000, Q.mk' 103 1000, Q.mk' 1 40, Q.mk' 1 125, Q.mk' 1 250, Q.mk' 3 1000],
           [Q.mk' 241 500, Q.mk' 257 1000, Q.mk' 89 500, Q.mk' 61 1000, Q.mk' 3 200, Q.mk' 1 200, Q.mk' 1 500],
           [Q.mk' 433 1000, Q.mk' 23 100, Q.mk' 159 1000, Q.mk' 123 1000, Q.mk' 21 500, Q.mk' 1 100, Q.mk' 3 1000],
           [Q.mk' 99 250, Q.mk' 53 250, Q.mk' 147 1000, Q.mk' 113 1000, Q.mk' 23 250, Q.mk' 4 125, Q.mk' 1 125],
           [Q.mk' 93 250, Q.mk' 199 1000, Q.mk' 69 500, Q.mk' 53 500, Q.mk' 87 1000, Q.mk' 73 1000, Q.mk' 1 40]]
  , fstar := [0, Q.mk' 495429480318318571 4143484800000000000,
              Q.mk' 1599181422865303542983 40494276950400000000000,
              Q.mk' 9478563809923248786066563 479654710477488000000000000,
              Q.mk' 2122515203884363570424637092556863 161286761375641022035824000000000000,
              Q.mk' 66843482863695158648533434358052603509 6598094146051870365335005392000000000000,
              Q.mk' 2292735529694438544327452564923735328413849 264086078958067690624387456812643200000000000]
  , gn_test := [Q.mk' (-3) 400, Q.mk' 19 2000, Q.mk' 11 1000, Q.mk' 11 1000, Q.mk' 11 1000, Q.mk' 11 1000, Q.mk' 3 500]
  , fn_lb := Q.mk' 4119011373557857210297379741152833546038501777 52553129712655470434253103905715996800000000000 }

theorem cert_n1_a1_valid : checkDualMaxCert cert_n1_a1 = true := by decide
theorem cert_n1_a32_valid : checkDualMaxCert cert_n1_a32 = true := by decide
theorem cert_n2_a1_valid : checkDualMaxCert cert_n2_a1 = true := by decide
theorem cert_n3_a1_valid : checkDualMaxCert cert_n3_a1 = true := by decide
theorem cert_n4_a1_valid : checkDualMaxCert cert_n4_a1 = true := by decide
theorem cert_n5_a1_valid : checkDualMaxCert cert_n5_a1 = true := by decide
theorem cert_n6_a1_valid : checkDualMaxCert cert_n6_a1 = true := by decide

/-- THEOREM 5(g) — Certified Breakdown of Drori-Teboulle 1/(4N+2), Over-Relaxation Failure,
    and Loss of Fejer Monotonicity (ALL under STRICTLY NONZERO gradients — zero tie-breaking!):
    1. N=1, alpha=1:   1/6 < fn_lb (ratio > 1.3940x);
    2. N=1, alpha=3/2: 2.0656*(1/8) < fn_lb (ratio = 2.065621x, rounded 2.066x), AND over-relaxation
       STRICTLY worsens worst-case error compared to alpha=1 (cert_n1_a1.fn_lb < cert_n1_a32.fn_lb)!
    3. N=2..5, alpha=1: strictly exceeds Drori-Teboulle 1/(4N+2) at every step;
    4. N=6, alpha=1:   2.0378*(1/26) < fn_lb (ratio = 2.037829x, rounded 2.038x Drori-Teboulle!)
       with Fejer norm growth ||x_6||_inf == 2101021/1000000 > 2! -/
theorem thm5_drori_teboulle_and_overrelaxation_breakdown :
    Q.mk' 1 6 < cert_n1_a1.fn_lb
    ∧ Q.mk' 13940 10000 * Q.mk' 1 6 < cert_n1_a1.fn_lb
    ∧ Q.mk' 20656 10000 * Q.mk' 1 8 < cert_n1_a32.fn_lb
    ∧ cert_n1_a1.fn_lb < cert_n1_a32.fn_lb
    ∧ Q.mk' 16245 10000 * Q.mk' 1 10 < cert_n2_a1.fn_lb
    ∧ Q.mk' 17892 10000 * Q.mk' 1 14 < cert_n3_a1.fn_lb
    ∧ Q.mk' 18882 10000 * Q.mk' 1 18 < cert_n4_a1.fn_lb
    ∧ Q.mk' 19438 10000 * Q.mk' 1 22 < cert_n5_a1.fn_lb
    ∧ Q.ofNat 2 * Q.mk' 1 26 < cert_n6_a1.fn_lb
    ∧ Q.mk' 20378 10000 * Q.mk' 1 26 < cert_n6_a1.fn_lb := by
  decide

/-- Strict unique-maximum coordinate under the 45-degree l_inf <-> l_1 isometry for both N=1
    witnesses: |T*(g_0)_1| < |T*(g_0)_2| strictly, eliminating all tie-breaking for Gauss-Southwell
    l_1 coordinate descent as well! -/
theorem thm5_n1_gauss_southwell_unique_max :
    let g1 := rot45Dual ⟨Q.mk' 7 15, Q.mk' (-1) 1000000⟩
    let g2 := rot45Dual ⟨Q.mk' 107 200, Q.mk' (-1) 1000000⟩
    Q.abs g1.x < Q.abs g1.y ∧ Q.zero < g1.y
    ∧ Q.abs g2.x < Q.abs g2.y ∧ Q.zero < g2.y := by
  decide

/-- Loss of Fejer monotonicity: at N=1 (alpha=1) ||x_1||_inf == 4400003/3000000 > 1;
    at N=1 (alpha=3/2) ||x_1||_inf == 3605003/2000000 > 1; at N=6 (alpha=1) ||x_6||_inf == 2101021/1000000 > 2! -/
theorem thm5_fejer_monotonicity_failure :
    let x1_a1 := (buildTrajectory 2 Q.one cert_n1_a1.gs)[2]!
    let x1_a32 := (buildTrajectory 2 (Q.mk' 3 2) cert_n1_a32.gs)[2]!
    let x6_a1 := (buildTrajectory 7 Q.one cert_n6_a1.gs)[7]!
    Q.eqv (listLInf x1_a1) (Q.mk' 4400003 3000000)
    ∧ Q.eqv (listLInf x1_a32) (Q.mk' 3605003 2000000)
    ∧ Q.eqv (listLInf x6_a1) (Q.mk' 2101021 1000000)
    ∧ Q.ofNat 2 < listLInf x6_a1 := by
  decide

/-- Certified global soundness proposition for a DualMaxCert:
    phi = evalDualMax cert is globally 1-strongly convex w.r.t. l_1 on Q^d,
    interpolates every trajectory point with global affine lower support,
    certifies f(x_N) >= cert.fn_lb, and enforces STRICT NONZERO gradient signs at every step
    and coordinate (zero tie-breaking ambiguity under sign(0)=0 SignGD and msign(0)=0 Muon!). -/
def DualMaxWitnessSound (cert : DualMaxCert) : Prop :=
  let xs := buildTrajectory cert.dim cert.alpha cert.gs
  (∀ (lam : Q) (u v : List Q),
    u.length = cert.dim → v.length = cert.dim → Q.zero ≤ lam → lam ≤ Q.one →
    evalDualMax cert (listMix lam u v)
      ≤ (Q.one - lam) * evalDualMax cert u + lam * evalDualMax cert v
        - Q.mk' 1 2 * (lam * (Q.one - lam)) * Q.sq (listL1 (listSub u v)))
  ∧ (∀ (r : Nat) (_hr : r < cert.steps + 1) (hxs : r < xs.length) (hgs : r < cert.gs.length) (hf : r < cert.fstar.length) (g : List Q),
      (cert.fstar[r]'hf) + listDot (xs[r]'hxs) (listSub g (cert.gs[r]'hgs)) ≤ evalDualMax cert g)
  ∧ (∀ (i : Nat) (_hi : i < cert.steps + 1) (hgs : i < cert.gs.length) (hf : i < cert.fstar.length),
      evalDualMax cert (cert.gs[i]'hgs) ≤ cert.fstar[i]'hf)
  ∧ (∀ (hN : cert.steps + 1 < xs.length),
      cert.fn_lb ≤ listDot (xs[cert.steps + 1]'hN) cert.gn_test - evalDualMax cert cert.gn_test)
  ∧ (∀ (k j : Nat) (_hk : k < cert.steps) (_hj : j < cert.dim)
        (hgk : k + 1 < cert.gs.length) (hgj : j < (cert.gs[k + 1]'hgk).length),
      if j ≤ k then Q.zero < (cert.gs[k + 1]'hgk)[j]'hgj
      else (cert.gs[k + 1]'hgk)[j]'hgj < Q.zero)

/-- Instantiated global soundness corollaries for all 7 multi-step witnesses:
    each `evalDualMax cert` is globally 1-strongly convex w.r.t. l_1 on Q^d,
    interpolates all trajectory points with global affine supports, and achieves its certified fn_lb! -/
theorem thm5_cert_n1_a1_sound : DualMaxWitnessSound cert_n1_a1 :=
  thm5_checkDualMaxCert_sound cert_n1_a1 cert_n1_a1_valid
theorem thm5_cert_n1_a32_sound : DualMaxWitnessSound cert_n1_a32 :=
  thm5_checkDualMaxCert_sound cert_n1_a32 cert_n1_a32_valid
theorem thm5_cert_n2_a1_sound : DualMaxWitnessSound cert_n2_a1 :=
  thm5_checkDualMaxCert_sound cert_n2_a1 cert_n2_a1_valid
theorem thm5_cert_n3_a1_sound : DualMaxWitnessSound cert_n3_a1 :=
  thm5_checkDualMaxCert_sound cert_n3_a1 cert_n3_a1_valid
theorem thm5_cert_n4_a1_sound : DualMaxWitnessSound cert_n4_a1 :=
  thm5_checkDualMaxCert_sound cert_n4_a1 cert_n4_a1_valid
theorem thm5_cert_n5_a1_sound : DualMaxWitnessSound cert_n5_a1 :=
  thm5_checkDualMaxCert_sound cert_n5_a1 cert_n5_a1_valid
theorem thm5_cert_n6_a1_sound : DualMaxWitnessSound cert_n6_a1 :=
  thm5_checkDualMaxCert_sound cert_n6_a1 cert_n6_a1_valid

/-- Depth-0 exact corollaries at alpha = 1 (f_1 <= R^2/4) and alpha = 3/2 (f_1 <= 2*R^2/7). -/
theorem thm5_depth0_alpha1_and_32_corollaries (g0_norm f0 f1 R : Q) :
    ((f1 ≤ f0 - Q.one * (Q.one - Q.mk' 1 2 * Q.one) * Q.sq g0_norm) →
     (f0 ≤ g0_norm * R - Q.mk' 1 2 * Q.sq g0_norm) →
     Q.ofNat 4 * f1 ≤ Q.sq R)
    ∧ ((f1 ≤ f0 - Q.mk' 3 2 * (Q.one - Q.mk' 1 2 * Q.mk' 3 2) * Q.sq g0_norm) →
       (f0 ≤ g0_norm * R - Q.mk' 1 2 * Q.sq g0_norm) →
       Q.mk' 7 2 * f1 ≤ Q.sq R) := by
  constructor
  · intro h1 h2
    have h := thm5_depth0_n1_upper_bound Q.one g0_norm f0 f1 R (by decide) h1 h2
    have heq : Q.eqv (Q.ofNat 4 * f1) (Q.ofNat 2 * (Q.one + Q.ofNat 2 * Q.one - Q.sq Q.one) * f1) := by
      unfold Q.eqv Q.ofNat Q.one Q.sq
      change (4 * f1.num) * (((1 * ((1 * (1 * 1)) * (1 * 1))) * f1.den : Nat) : Int)
           = (2 * ((1 * ((1 * 1 : Nat) : Int) + (2 * 1) * 1) * ((1 * 1 : Nat) : Int) + (-(1 * 1)) * ((1 * (1 * 1) : Nat) : Int)) * f1.num)
             * ((1 * f1.den : Nat) : Int)
      simp only [Nat.one_mul, Nat.mul_one]; grind
    exact Q.le_of_eqv_left heq h
  · intro h1 h2
    have h := thm5_depth0_n1_upper_bound (Q.mk' 3 2) g0_norm f0 f1 R (by decide) h1 h2
    have heq : Q.eqv (Q.mk' 7 2 * f1) (Q.ofNat 2 * (Q.one + Q.ofNat 2 * Q.mk' 3 2 - Q.sq (Q.mk' 3 2)) * f1) := by
      have hc : Q.eqv (Q.ofNat 2 * (Q.one + Q.ofNat 2 * Q.mk' 3 2 - Q.sq (Q.mk' 3 2))) (Q.mk' 7 2) := by decide
      let k := Q.ofNat 2 * (Q.one + Q.ofNat 2 * Q.mk' 3 2 - Q.sq (Q.mk' 3 2))
      unfold Q.eqv at hc ⊢
      change (7 * f1.num) * ((k.den * f1.den : Nat) : Int) = (k.num * f1.num) * ((2 * f1.den : Nat) : Int)
      change k.num * 2 = 7 * (k.den : Int) at hc
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    exact Q.le_of_eqv_left heq h

end ConvexSDSeparation
end BanachPEP