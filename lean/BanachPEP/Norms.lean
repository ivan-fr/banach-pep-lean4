/-
  BanachPEP/Norms.lean
  Exact vector and 2x2 matrix norms over Q:
  - Primal / dual pairs: (l_inf, l_1), (l_1, l_inf), (l_2, l_2), and diagonal 2x2 matrices
    under operator norm (||.||_op) and nuclear norm (||.||_nuc).
  - Universal dual pairing inequality, weighted Cauchy-Schwarz inequality (for 1-strongly
    convex quadratic dual potentials w.r.t. l_1 and l_inf), and exact parallelogram violations.
-/
import BanachPEP.RatArith

namespace BanachPEP

open Q

/-- 2D vector over Q. -/
structure Vec2 where
  x : Q
  y : Q
  deriving Repr

/-- 2x2 matrix over Q. -/
structure Mat2 where
  a : Q
  b : Q
  c : Q
  d : Q
  deriving Repr

namespace Vec2

def zero : Vec2 := ⟨Q.zero, Q.zero⟩
def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩
def smul (t : Q) (u : Vec2) : Vec2 := ⟨t * u.x, t * u.y⟩
def dot (u v : Vec2) : Q := u.x * v.x + u.y * v.y

/-- l_1 norm: |x| + |y|. -/
def l1 (u : Vec2) : Q := Q.abs u.x + Q.abs u.y

/-- l_inf norm: max(|x|, |y|). -/
def linf (u : Vec2) : Q := Q.max (Q.abs u.x) (Q.abs u.y)

/-- Squared l_2 norm: x^2 + y^2. -/
def l2Sq (u : Vec2) : Q := Q.sq u.x + Q.sq u.y

/-- Convex combination (1 - lam) u + lam v. -/
def mix (lam : Q) (u v : Vec2) : Vec2 :=
  add (smul (Q.one - lam) u) (smul lam v)

/-- Midpoint (u + v) / 2. -/
def mid (u v : Vec2) : Vec2 :=
  smul (Q.mk' 1 2) (add u v)

/-- Diagonal isometric embedding of Vec2 into Mat2: diag(u.x, u.y). -/
def toDiagMat2 (u : Vec2) : Mat2 := ⟨u.x, Q.zero, Q.zero, u.y⟩

theorem l1_nonneg (u : Vec2) : Q.zero ≤ l1 u := by
  unfold l1
  have h := Q.add_le_add (Q.abs_nonneg u.x) (Q.abs_nonneg u.y)
  have hz : Q.eqv Q.zero (Q.zero + Q.zero) := by decide
  exact Q.le_of_eqv_left hz h

theorem linf_nonneg (u : Vec2) : Q.zero ≤ linf u := by
  unfold linf
  exact Q.le_trans (Q.abs_nonneg u.x) (Q.le_max_left _ _)

private theorem mul_le_abs_mul_abs (a b : Q) : a * b ≤ Q.abs a * Q.abs b := by
  change (a.num * b.num) * ((a.den * b.den : Nat) : Int)
      ≤ ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * ((a.den * b.den : Nat) : Int)
  have hd : (0 : Int) < ((a.den * b.den : Nat) : Int) := by
    rw [Int.natCast_mul]; exact Int.mul_pos (Q.den_pos_int a) (Q.den_pos_int b)
  have hnum : a.num * b.num ≤ (a.num.natAbs : Int) * (b.num.natAbs : Int) := by
    by_cases h1 : 0 ≤ a.num <;> by_cases h2 : 0 ≤ b.num
    · have e1 : (a.num.natAbs : Int) = a.num := by omega
      have e2 : (b.num.natAbs : Int) = b.num := by omega
      rw [e1, e2]; exact Int.le_refl _
    · have e1 : (a.num.natAbs : Int) = a.num := by omega
      have e2 : (b.num.natAbs : Int) = -b.num := by omega
      rw [e1, e2]
      have hp : 0 ≤ a.num * (-b.num) := Int.mul_nonneg h1 (by omega)
      have hn : a.num * (-b.num) = -(a.num * b.num) := Int.mul_neg _ _
      omega
    · have e1 : (a.num.natAbs : Int) = -a.num := by omega
      have e2 : (b.num.natAbs : Int) = b.num := by omega
      rw [e1, e2]
      have hp : 0 ≤ (-a.num) * b.num := Int.mul_nonneg (by omega) h2
      have hn : (-a.num) * b.num = -(a.num * b.num) := Int.neg_mul _ _
      omega
    · have e1 : (a.num.natAbs : Int) = -a.num := by omega
      have e2 : (b.num.natAbs : Int) = -b.num := by omega
      rw [e1, e2, Int.neg_mul_neg]; exact Int.le_refl _
  exact Int.mul_le_mul_of_nonneg_right hnum (Int.le_of_lt hd)

/-- Exact dual pairing inequality: <g, x> <= ||g||_1 * ||x||_inf. -/
theorem dot_le_l1_mul_linf (g x : Vec2) : dot g x ≤ l1 g * linf x := by
  unfold dot l1 linf
  have hx := Q.le_trans (mul_le_abs_mul_abs g.x x.x)
    (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg g.x) (Q.le_max_left (Q.abs x.x) (Q.abs x.y)))
  have hy := Q.le_trans (mul_le_abs_mul_abs g.y x.y)
    (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg g.y) (Q.le_max_right (Q.abs x.x) (Q.abs x.y)))
  have hsum := Q.add_le_add hx hy
  have hdist : Q.eqv (Q.abs g.x * Q.max (Q.abs x.x) (Q.abs x.y) + Q.abs g.y * Q.max (Q.abs x.x) (Q.abs x.y))
                     ((Q.abs g.x + Q.abs g.y) * Q.max (Q.abs x.x) (Q.abs x.y)) := by
    let m := Q.max (Q.abs x.x) (Q.abs x.y)
    let a := Q.abs g.x
    let b := Q.abs g.y
    unfold Q.eqv
    change (a.num * m.num * ((b.den * m.den : Nat) : Int) + b.num * m.num * ((a.den * m.den : Nat) : Int))
           * (((a.den * b.den) * m.den : Nat) : Int)
         = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * m.num)
           * (((a.den * m.den) * (b.den * m.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    grind
  exact Q.le_of_eqv_right hdist hsum

/-- Weighted Cauchy-Schwarz for 2D l_1 norm: for any t > 0,
    (||v||_1)^2 <= (1 + t) v.x^2 + (1 + 1/t) v.y^2.
    Proved via exact SOS identity: t * ((1 + t) x^2 + (1 + 1/t) y^2 - (|x| + |y|)^2) = (t |x| - |y|)^2 >= 0. -/
theorem l1_sq_le_weighted_quad (v : Vec2) (t : Q) (ht : Q.zero < t) :
    Q.sq (l1 v) ≤ (Q.one + t) * Q.sq v.x + (Q.one + Q.invPos t ht) * Q.sq v.y := by
  let ax : Int := (v.x.num.natAbs : Int)
  let ay : Int := (v.y.num.natAbs : Int)
  have hax_sq : ax * ax = v.x.num * v.x.num := by
    by_cases h : 0 ≤ v.x.num
    · have : ax = v.x.num := by omega
      rw [this]
    · have : ax = -v.x.num := by omega
      rw [this, Int.neg_mul_neg]
  have hay_sq : ay * ay = v.y.num * v.y.num := by
    by_cases h : 0 ≤ v.y.num
    · have : ay = v.y.num := by omega
      rw [this]
    · have : ay = -v.y.num := by omega
      rw [this, Int.neg_mul_neg]
  have htn : 0 < t.num := by
    change (0 : Int) * (t.den : Int) < t.num * (1 : Int) at ht
    omega
  have hxd := Q.den_pos_int v.x
  have hyd := Q.den_pos_int v.y
  let s : Int := t.num * ax * (v.y.den : Int) - (t.den : Int) * ay * (v.x.den : Int)
  have hs_nn : 0 ≤ s * s := by
    rcases Int.le_total 0 s with h | h
    · exact Int.mul_nonneg h h
    · have hp := Int.mul_nonneg (show 0 ≤ -s by omega) (show 0 ≤ -s by omega)
      rw [Int.neg_mul_neg] at hp; exact hp
  have hto : (t.num.toNat : Int) = t.num := Int.toNat_of_nonneg (Int.le_of_lt htn)
  let D : Int := (v.x.den : Int) * (v.y.den : Int)
  have hD2 : 0 < D * D := Int.mul_pos (Int.mul_pos hxd hyd) (Int.mul_pos hxd hyd)
  have hprod_nn : 0 ≤ (s * s) * (D * D) := Int.mul_nonneg hs_nn (Int.le_of_lt hD2)
  unfold Q.sq l1 Q.invPos Q.one Q.abs
  change ((ax * (v.y.den : Int) + ay * (v.x.den : Int)) * (ax * (v.y.den : Int) + ay * (v.x.den : Int)))
         * ((((1 * t.den) * (v.x.den * v.x.den)) * ((1 * t.num.toNat) * (v.y.den * v.y.den)) : Nat) : Int)
       ≤ (((1 * (t.den : Int) + t.num * 1) * (v.x.num * v.x.num)) * (((1 * t.num.toNat) * (v.y.den * v.y.den) : Nat) : Int)
          + ((1 * (t.num.toNat : Int) + (t.den : Int) * 1) * (v.y.num * v.y.num)) * (((1 * t.den) * (v.x.den * v.x.den) : Nat) : Int))
         * (((v.x.den * v.y.den) * (v.x.den * v.y.den) : Nat) : Int)
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul, hto]
  rw [← hax_sq, ← hay_sq]
  have hident :
      (((t.den : Int) + t.num) * (ax * ax) * (t.num * ((v.y.den : Int) * (v.y.den : Int)))
        + (t.num + (t.den : Int)) * (ay * ay) * ((t.den : Int) * ((v.x.den : Int) * (v.x.den : Int))))
        * (((v.x.den : Int) * (v.y.den : Int)) * ((v.x.den : Int) * (v.y.den : Int)))
      - (ax * (v.y.den : Int) + ay * (v.x.den : Int)) * (ax * (v.y.den : Int) + ay * (v.x.den : Int))
        * ((t.den : Int) * ((v.x.den : Int) * (v.x.den : Int)) * (t.num * ((v.y.den : Int) * (v.y.den : Int))))
      = (s * s) * (D * D) := by
    dsimp only [s, D]
    grind
  omega

/-- Parallelogram law strictly fails in (R^2, l_1): ||e1+e2||_1^2 + ||e1-e2||_1^2 = 8 > 4. -/
theorem l1_parallelogram_violation :
    let e1 : Vec2 := ⟨Q.one, Q.zero⟩
    let e2 : Vec2 := ⟨Q.zero, Q.one⟩
    Q.ofNat 2 * (Q.sq (l1 e1) + Q.sq (l1 e2)) < Q.sq (l1 (add e1 e2)) + Q.sq (l1 (sub e1 e2)) := by
  decide

/-- Parallelogram law strictly fails in (R^2, l_inf): ||(1,1)+(1,-1)||_inf^2 + ||(1,1)-(1,-1)||_inf^2 = 8 > 4. -/
theorem linf_parallelogram_violation :
    let u : Vec2 := ⟨Q.one, Q.one⟩
    let v : Vec2 := ⟨Q.one, -Q.one⟩
    Q.ofNat 2 * (Q.sq (linf u) + Q.sq (linf v)) < Q.sq (linf (add u v)) + Q.sq (linf (sub u v)) := by
  decide

end Vec2

namespace Mat2

/-- Frobenius inner product <A, B>_F = tr(A^T B). -/
def frobDot (X Y : Mat2) : Q :=
  X.a * Y.a + X.b * Y.b + X.c * Y.c + X.d * Y.d

/-- Exact operator norm on diagonal 2x2 matrices: max(|a|, |d|). -/
def diagOpNorm (X : Mat2) : Q := Q.max (Q.abs X.a) (Q.abs X.d)

/-- Exact nuclear norm on diagonal 2x2 matrices: |a| + |d|. -/
def diagNucNorm (X : Mat2) : Q := Q.abs X.a + Q.abs X.d

/-- Isometric embedding theorem: diagonal 2x2 matrices under (||.||_op, ||.||_nuc)
    preserve primal norm, dual norm, and inner product identically with (R^2, l_inf, l_1). -/
theorem diag_isometry_norms (u v : Vec2) :
    diagOpNorm (Vec2.toDiagMat2 u) = Vec2.linf u
    ∧ diagNucNorm (Vec2.toDiagMat2 u) = Vec2.l1 u
    ∧ Q.eqv (frobDot (Vec2.toDiagMat2 u) (Vec2.toDiagMat2 v)) (Vec2.dot u v) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold frobDot Vec2.toDiagMat2 Vec2.dot Q.eqv Q.zero
  change (((u.x.num * v.x.num * 1 + (0 * 0) * ((u.x.den * v.x.den : Nat) : Int)) * 1
           + (0 * 0) * (((u.x.den * v.x.den) * (1 * 1) : Nat) : Int)) * ((u.y.den * v.y.den : Nat) : Int)
          + (u.y.num * v.y.num) * ((((u.x.den * v.x.den) * (1 * 1)) * (1 * 1) : Nat) : Int))
         * (((u.x.den * v.x.den) * (u.y.den * v.y.den) : Nat) : Int)
       = ((u.x.num * v.x.num) * ((u.y.den * v.y.den : Nat) : Int)
          + (u.y.num * v.y.num) * ((u.x.den * v.x.den : Nat) : Int))
         * (((((u.x.den * v.x.den) * (1 * 1)) * (1 * 1)) * (u.y.den * v.y.den) : Nat) : Int)
  simp only [Nat.mul_one, Int.mul_one, Int.zero_mul, Int.add_zero]

end Mat2
end BanachPEP
