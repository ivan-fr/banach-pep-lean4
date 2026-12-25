/-
  BanachPEP/NonconvexPhi.lean
  Theorem 4 — Two-Sided Failure of Naive Euclidean Nonconvex Interpolation &
  Exact Universal Soundness of the Banach Midpoint Conjugate Phi_{E, L}.

  We prove:
  1. Universal Soundness of Phi_{E, L}: for ANY function f : Vec2 -> Q, g : Vec2 -> Vec2
     satisfying upper/lower L-smooth quadratic bounds in (R^2, ||.||_inf), for ALL x, y, w : Vec2:
       f y - f x - (1/2) <g x + g y, y - x>
         <= -<g y - g x, w> + (L/2) ||(y - x)/2 + w||_inf^2 + (L/2) ||(y - x)/2 - w||_inf^2.
  2. Unsoundness of Naive Euclidean Nonconvex Bound (Witness A):
     We define the explicit global C^{1,1} function
       f_A(x, y) = psi(x + y) + (1/4)(x^2 - y^2),  grad f_A(x, y) = (psi'(x+y) + x/2, psi'(x+y) - y/2),
     prove UNIVERSALLY forall p q : Vec2, ||grad f_A(p) - grad f_A(q)||_1 <= ||p - q||_inf,
     and prove at p1=(0,0), p2=(1,1):
       f_A(p2) - f_A(p1) - (1/2)<g1+g2, p2-p1> = 1/4 > 0 = (1/4)||p2-p1||_inf^2 - (1/4)||g2-g1||_1^2,
     matching the exact Banach Midpoint Conjugate Phi_{l_inf, 1}((1,1), (1/2,-1/2)) = 1/4!
  3. Banach Schwarz Obstruction (Witness B):
     Universally for ANY 1-smooth function (f, g) in (R^2, ||.||_inf) with g(0,0)=(0,0) and g(1,0)=(0, alpha):
       |alpha| <= 1/2  (factor-of-2 tighter than naive Lipschitz/Euclidean bound |alpha| <= 1!),
     and exact attainment by f_B(x, y) = (1/2) x y (proved universally globally 1-smooth!).
-/
import BanachPEP.Norms

namespace BanachPEP

open Q

namespace NonconvexPhi

/-- Quadratic upper and lower L-smoothness bounds for a pair (f, g) on (Vec2, ||.||_inf). -/
def IsSmoothQuadBoundsLInf (L : Q) (f : Vec2 → Q) (g : Vec2 → Vec2) : Prop :=
  (∀ x z : Vec2, f z ≤ f x + Vec2.dot (g x) (Vec2.sub z x) + Q.mk' 1 2 * L * Q.sq (Vec2.linf (Vec2.sub z x)))
  ∧ (∀ x z : Vec2, f x + Vec2.dot (g x) (Vec2.sub z x) - Q.mk' 1 2 * L * Q.sq (Vec2.linf (Vec2.sub z x)) ≤ f z)

/-- THEOREM 4(a) — Universal Soundness of the Banach Midpoint Conjugate Phi_{E, L}:
    For EVERY L-smooth (f, g) on (R^2, ||.||_inf) and EVERY x, y, w : Vec2:
      f y - f x - (1/2)<g x + g y, y - x>
        <= -<g y - g x, w> + (L/2)||(y-x)/2 + w||_inf^2 + (L/2)||(y-x)/2 - w||_inf^2. -/
theorem thm4_banach_midpoint_conjugate_sound
    (L : Q) (f : Vec2 → Q) (g : Vec2 → Vec2)
    (hs : IsSmoothQuadBoundsLInf L f g) (x y w : Vec2) :
    let d := Vec2.sub y x
    let half_d := Vec2.smul (Q.mk' 1 2) d
    let zx := Vec2.add half_d w
    let zy := Vec2.sub w half_d
    f y - f x - Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d
      ≤ -(Vec2.dot (Vec2.sub (g y) (g x)) w)
        + Q.mk' 1 2 * L * Q.sq (Vec2.linf zx)
        + Q.mk' 1 2 * L * Q.sq (Vec2.linf zy) := by
  intro d half_d zx zy
  let z := Vec2.add (Vec2.mid x y) w
  have hup := hs.1 x z
  have hlo := hs.2 y z
  have hcomb := Q.le_trans hlo hup
  -- Prove z - x == half_d + w and z - y == w - half_d coordinatewise
  have hzx_x : Q.eqv (Vec2.sub z x).x zx.x := by
    unfold Q.eqv
    change ((1 * (x.x.num * (y.x.den : Int) + y.x.num * (x.x.den : Int)) * (w.x.den : Int)
             + w.x.num * ((2 * (x.x.den * y.x.den) : Nat) : Int)) * (x.x.den : Int)
            + (-x.x.num) * (((2 * (x.x.den * y.x.den)) * w.x.den : Nat) : Int))
           * (((2 * (y.x.den * x.x.den)) * w.x.den : Nat) : Int)
         = (1 * (y.x.num * (x.x.den : Int) + (-x.x.num) * (y.x.den : Int)) * (w.x.den : Int)
            + w.x.num * ((2 * (y.x.den * x.x.den) : Nat) : Int))
           * ((((2 * (x.x.den * y.x.den)) * w.x.den) * x.x.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hzx_y : Q.eqv (Vec2.sub z x).y zx.y := by
    unfold Q.eqv
    change ((1 * (x.y.num * (y.y.den : Int) + y.y.num * (x.y.den : Int)) * (w.y.den : Int)
             + w.y.num * ((2 * (x.y.den * y.y.den) : Nat) : Int)) * (x.y.den : Int)
            + (-x.y.num) * (((2 * (x.y.den * y.y.den)) * w.y.den : Nat) : Int))
           * (((2 * (y.y.den * x.y.den)) * w.y.den : Nat) : Int)
         = (1 * (y.y.num * (x.y.den : Int) + (-x.y.num) * (y.y.den : Int)) * (w.y.den : Int)
            + w.y.num * ((2 * (y.y.den * x.y.den) : Nat) : Int))
           * ((((2 * (x.y.den * y.y.den)) * w.y.den) * x.y.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hzy_x : Q.eqv (Vec2.sub z y).x zy.x := by
    unfold Q.eqv
    change ((1 * (x.x.num * (y.x.den : Int) + y.x.num * (x.x.den : Int)) * (w.x.den : Int)
             + w.x.num * ((2 * (x.x.den * y.x.den) : Nat) : Int)) * (y.x.den : Int)
            + (-y.x.num) * (((2 * (x.x.den * y.x.den)) * w.x.den : Nat) : Int))
           * ((w.x.den * (2 * (y.x.den * x.x.den)) : Nat) : Int)
         = (w.x.num * ((2 * (y.x.den * x.x.den) : Nat) : Int)
            + (-(1 * (y.x.num * (x.x.den : Int) + (-x.x.num) * (y.x.den : Int)))) * (w.x.den : Int))
           * ((((2 * (x.x.den * y.x.den)) * w.x.den) * y.x.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hzy_y : Q.eqv (Vec2.sub z y).y zy.y := by
    unfold Q.eqv
    change ((1 * (x.y.num * (y.y.den : Int) + y.y.num * (x.y.den : Int)) * (w.y.den : Int)
             + w.y.num * ((2 * (x.y.den * y.y.den) : Nat) : Int)) * (y.y.den : Int)
            + (-y.y.num) * (((2 * (x.y.den * y.y.den)) * w.y.den : Nat) : Int))
           * ((w.y.den * (2 * (y.y.den * x.y.den)) : Nat) : Int)
         = (w.y.num * ((2 * (y.y.den * x.y.den) : Nat) : Int)
            + (-(1 * (y.y.num * (x.y.den : Int) + (-x.y.num) * (y.y.den : Int)))) * (w.y.den : Int))
           * ((((2 * (x.y.den * y.y.den)) * w.y.den) * y.y.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  -- Helper: eqv preserves abs, max, sq
  have abs_eqv : ∀ {a b : Q}, Q.eqv a b → Q.eqv (Q.abs a) (Q.abs b) := by
    intro a b h
    unfold Q.eqv at h ⊢
    change (a.num.natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (a.den : Int)
    have ha := Q.den_pos_int a; have hb := Q.den_pos_int b
    by_cases h1 : 0 ≤ a.num <;> by_cases h2 : 0 ≤ b.num
    · have e1 : (a.num.natAbs : Int) = a.num := by omega
      have e2 : (b.num.natAbs : Int) = b.num := by omega
      rw [e1, e2]; exact h
    · exfalso
      have hp : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg h1 (Int.le_of_lt hb)
      have hn : b.num * (a.den : Int) < 0 := by
        have := Int.mul_pos (show 0 < -b.num by omega) ha; grind
      omega
    · exfalso
      have hp : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg h2 (Int.le_of_lt ha)
      have hn : a.num * (b.den : Int) < 0 := by
        have := Int.mul_pos (show 0 < -a.num by omega) hb; grind
      omega
    · have e1 : (a.num.natAbs : Int) = -a.num := by omega
      have e2 : (b.num.natAbs : Int) = -b.num := by omega
      rw [e1, e2]; grind
  have linf_eqv : ∀ {u v : Vec2}, Q.eqv u.x v.x → Q.eqv u.y v.y → Q.eqv (Vec2.linf u) (Vec2.linf v) := by
    intro u v hx hy
    apply Q.eqv_of_le_antisymm
    · apply Q.max_le
      · exact Q.le_of_eqv_left (abs_eqv hx) (Q.le_max_left _ _)
      · exact Q.le_of_eqv_left (abs_eqv hy) (Q.le_max_right _ _)
    · apply Q.max_le
      · exact Q.le_of_eqv_left (abs_eqv (Q.eqv_symm hx)) (Q.le_max_left _ _)
      · exact Q.le_of_eqv_left (abs_eqv (Q.eqv_symm hy)) (Q.le_max_right _ _)
  have sq_eqv : ∀ {a b : Q}, Q.eqv a b → Q.eqv (Q.sq a) (Q.sq b) := by
    intro a b h; unfold Q.eqv at h ⊢
    change (a.num * a.num) * ((b.den * b.den : Nat) : Int) = (b.num * b.num) * ((a.den * a.den : Nat) : Int)
    simp only [Int.natCast_mul]
    have : (a.num * (b.den : Int)) * (a.num * (b.den : Int)) = (b.num * (a.den : Int)) * (b.num * (a.den : Int)) := by rw [h]
    grind
  have hqzx : Q.eqv (Q.sq (Vec2.linf (Vec2.sub z x))) (Q.sq (Vec2.linf zx)) := sq_eqv (linf_eqv hzx_x hzx_y)
  have hqzy : Q.eqv (Q.sq (Vec2.linf (Vec2.sub z y))) (Q.sq (Vec2.linf zy)) := sq_eqv (linf_eqv hzy_x hzy_y)
  have hdot : Q.eqv
      (Vec2.dot (g x) (Vec2.sub z x) - Vec2.dot (g y) (Vec2.sub z y))
      (Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d - Vec2.dot (Vec2.sub (g y) (g x)) w) := by
    have hdx : Q.eqv (Vec2.dot (g x) (Vec2.sub z x)) (Vec2.dot (g x) zx) := by
      unfold Q.eqv at hzx_x hzx_y ⊢
      change ((g x).x.num * (Vec2.sub z x).x.num * (((g x).y.den * (Vec2.sub z x).y.den : Nat) : Int)
              + (g x).y.num * (Vec2.sub z x).y.num * (((g x).x.den * (Vec2.sub z x).x.den : Nat) : Int))
             * ((((g x).x.den * zx.x.den) * ((g x).y.den * zx.y.den) : Nat) : Int)
           = ((g x).x.num * zx.x.num * (((g x).y.den * zx.y.den : Nat) : Int)
              + (g x).y.num * zx.y.num * (((g x).x.den * zx.x.den : Nat) : Int))
             * ((((g x).x.den * (Vec2.sub z x).x.den) * ((g x).y.den * (Vec2.sub z x).y.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hdy : Q.eqv (Vec2.dot (g y) (Vec2.sub z y)) (Vec2.dot (g y) zy) := by
      unfold Q.eqv at hzy_x hzy_y ⊢
      change ((g y).x.num * (Vec2.sub z y).x.num * (((g y).y.den * (Vec2.sub z y).y.den : Nat) : Int)
              + (g y).y.num * (Vec2.sub z y).y.num * (((g y).x.den * (Vec2.sub z y).x.den : Nat) : Int))
             * ((((g y).x.den * zy.x.den) * ((g y).y.den * zy.y.den) : Nat) : Int)
           = ((g y).x.num * zy.x.num * (((g y).y.den * zy.y.den : Nat) : Int)
              + (g y).y.num * zy.y.num * (((g y).x.den * zy.x.den : Nat) : Int))
             * ((((g y).x.den * (Vec2.sub z y).x.den) * ((g y).y.den * (Vec2.sub z y).y.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hsub_eq : Q.eqv (Vec2.dot (g x) (Vec2.sub z x) - Vec2.dot (g y) (Vec2.sub z y))
                         (Vec2.dot (g x) zx - Vec2.dot (g y) zy) := by
      let a := Vec2.dot (g x) (Vec2.sub z x)
      let b := Vec2.dot (g x) zx
      let c := Vec2.dot (g y) (Vec2.sub z y)
      let e := Vec2.dot (g y) zy
      unfold Q.eqv at hdx hdy ⊢
      change (a.num * (c.den : Int) + (-c.num) * (a.den : Int)) * ((b.den * e.den : Nat) : Int)
           = (b.num * (e.den : Int) + (-e.num) * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    apply Q.eqv_trans hsub_eq
    have h1d : ∀ (gx gy dd ww : Q),
        Q.eqv (gx * (Q.mk' 1 2 * dd + ww) - gy * (ww - Q.mk' 1 2 * dd))
              (Q.mk' 1 2 * ((gx + gy) * dd) - (gy - gx) * ww) := by
      intro gx gy dd ww
      unfold Q.eqv
      change (gx.num * (1 * dd.num * (ww.den : Int) + ww.num * ((2 * dd.den : Nat) : Int))
              * ((gy.den * (ww.den * (2 * dd.den)) : Nat) : Int)
              + (-(gy.num * (ww.num * ((2 * dd.den : Nat) : Int) + (-(1 * dd.num)) * (ww.den : Int))))
              * ((gx.den * ((2 * dd.den) * ww.den) : Nat) : Int))
             * (((2 * ((gx.den * gy.den) * dd.den)) * ((gy.den * gx.den) * ww.den) : Nat) : Int)
           = (1 * ((gx.num * (gy.den : Int) + gy.num * (gx.den : Int)) * dd.num)
              * (((gy.den * gx.den) * ww.den : Nat) : Int)
              + (-((gy.num * (gx.den : Int) + (-gx.num) * (gy.den : Int)) * ww.num))
              * ((2 * ((gx.den * gy.den) * dd.den) : Nat) : Int))
             * (((gx.den * ((2 * dd.den) * ww.den)) * (gy.den * (ww.den * (2 * dd.den))) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hx := h1d (g x).x (g y).x d.x w.x
    have hy := h1d (g x).y (g y).y d.y w.y
    let ax := (g x).x * zx.x; let ay := (g x).y * zx.y
    let bx := (g y).x * zy.x; let by_ := (g y).y * zy.y
    let cx := Q.mk' 1 2 * (((g x).x + (g y).x) * d.x)
    let cy := Q.mk' 1 2 * (((g x).y + (g y).y) * d.y)
    let ex := ((g y).x - (g x).x) * w.x
    let ey := ((g y).y - (g x).y) * w.y
    have hxy : Q.eqv ((ax + ay) - (bx + by_)) ((cx + cy) - (ex + ey)) := by
      have hx' : Q.eqv (ax - bx) (cx - ex) := hx
      have hy' : Q.eqv (ay - by_) (cy - ey) := hy
      unfold Q.eqv at hx' hy' ⊢
      change ((ax.num * (ay.den : Int) + ay.num * (ax.den : Int)) * ((bx.den * by_.den : Nat) : Int)
              + (-(bx.num * (by_.den : Int) + by_.num * (bx.den : Int))) * ((ax.den * ay.den : Nat) : Int))
             * (((cx.den * cy.den) * (ex.den * ey.den) : Nat) : Int)
           = ((cx.num * (cy.den : Int) + cy.num * (cx.den : Int)) * ((ex.den * ey.den : Nat) : Int)
              + (-(ex.num * (ey.den : Int) + ey.num * (ex.den : Int))) * ((cx.den * cy.den : Nat) : Int))
             * (((ax.den * ay.den) * (bx.den * by_.den) : Nat) : Int)
      change (ax.num * (bx.den : Int) + (-bx.num) * (ax.den : Int)) * ((cx.den * ex.den : Nat) : Int)
           = (cx.num * (ex.den : Int) + (-ex.num) * (cx.den : Int)) * ((ax.den * bx.den : Nat) : Int) at hx'
      change (ay.num * (by_.den : Int) + (-by_.num) * (ay.den : Int)) * ((cy.den * ey.den : Nat) : Int)
           = (cy.num * (ey.den : Int) + (-ey.num) * (cy.den : Int)) * ((ay.den * by_.den : Nat) : Int) at hy'
      simp only [Int.natCast_mul] at hx' hy' ⊢
      grind
    have hhalf_dist : Q.eqv (cx + cy) (Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d) := by
      let p := ((g x).x + (g y).x) * d.x
      let q := ((g x).y + (g y).y) * d.y
      unfold Q.eqv
      change (1 * p.num * ((2 * q.den : Nat) : Int) + 1 * q.num * ((2 * p.den : Nat) : Int))
             * ((2 * (p.den * q.den) : Nat) : Int)
           = (1 * (p.num * (q.den : Int) + q.num * (p.den : Int)))
             * (((2 * p.den) * (2 * q.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hfinal : Q.eqv ((cx + cy) - (ex + ey)) (Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d - Vec2.dot (Vec2.sub (g y) (g x)) w) := by
      let lhs1 := cx + cy
      let rhs1 := Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d
      let k := ex + ey
      unfold Q.eqv at hhalf_dist ⊢
      change (lhs1.num * (k.den : Int) + (-k.num) * (lhs1.den : Int)) * ((rhs1.den * k.den : Nat) : Int)
           = (rhs1.num * (k.den : Int) + (-k.num) * (rhs1.den : Int)) * ((lhs1.den * k.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact Q.eqv_trans hxy hfinal
  let A := f y
  let B := f x
  let D1 := Vec2.dot (g y) (Vec2.sub z y)
  let D2 := Vec2.dot (g x) (Vec2.sub z x)
  let P1 := Q.mk' 1 2 * L * Q.sq (Vec2.linf (Vec2.sub z y))
  let P2 := Q.mk' 1 2 * L * Q.sq (Vec2.linf (Vec2.sub z x))
  let Q1 := Q.mk' 1 2 * L * Q.sq (Vec2.linf zy)
  let Q2 := Q.mk' 1 2 * L * Q.sq (Vec2.linf zx)
  let S := Q.mk' 1 2 * Vec2.dot (Vec2.add (g x) (g y)) d
  let W := Vec2.dot (Vec2.sub (g y) (g x)) w
  have hP1 : Q.eqv P1 Q1 := by
    unfold Q.eqv at hqzy ⊢
    change (1 * L.num * (Q.sq (Vec2.linf (Vec2.sub z y))).num) * (((2 * L.den) * (Q.sq (Vec2.linf zy)).den : Nat) : Int)
         = (1 * L.num * (Q.sq (Vec2.linf zy)).num) * (((2 * L.den) * (Q.sq (Vec2.linf (Vec2.sub z y))).den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hP2 : Q.eqv P2 Q2 := by
    unfold Q.eqv at hqzx ⊢
    change (1 * L.num * (Q.sq (Vec2.linf (Vec2.sub z x))).num) * (((2 * L.den) * (Q.sq (Vec2.linf zx)).den : Nat) : Int)
         = (1 * L.num * (Q.sq (Vec2.linf zx)).num) * (((2 * L.den) * (Q.sq (Vec2.linf (Vec2.sub z x))).den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hstep1 : A - B - (D2 - D1) ≤ P2 + P1 := by
    change ((A.num * (D1.den : Int) + D1.num * (A.den : Int)) * (P1.den : Int)
            + (-P1.num) * ((A.den * D1.den : Nat) : Int))
           * (((B.den * D2.den) * P2.den : Nat) : Int)
         ≤ ((B.num * (D2.den : Int) + D2.num * (B.den : Int)) * (P2.den : Int)
            + P2.num * ((B.den * D2.den : Nat) : Int))
           * (((A.den * D1.den) * P1.den : Nat) : Int) at hcomb
    change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((D2.den * D1.den : Nat) : Int)
            + (-(D2.num * (D1.den : Int) + (-D1.num) * (D2.den : Int))) * ((A.den * B.den : Nat) : Int))
           * ((P2.den * P1.den : Nat) : Int)
         ≤ (P2.num * (P1.den : Int) + P1.num * (P2.den : Int))
           * (((A.den * B.den) * (D2.den * D1.den) : Nat) : Int)
    simp only [Int.natCast_mul] at hcomb ⊢
    grind
  have hstep2 : A - B - (S - W) ≤ Q2 + Q1 := by
    have hL : Q.eqv (A - B - (S - W)) (A - B - (D2 - D1)) := by
      let ab := A - B; let d21 := D2 - D1; let sw := S - W
      unfold Q.eqv at hdot ⊢
      change (ab.num * (sw.den : Int) + (-sw.num) * (ab.den : Int)) * ((ab.den * d21.den : Nat) : Int)
           = (ab.num * (d21.den : Int) + (-d21.num) * (ab.den : Int)) * ((ab.den * sw.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hR : Q.eqv (P2 + P1) (Q2 + Q1) := by
      unfold Q.eqv at hP1 hP2 ⊢
      change (P2.num * (P1.den : Int) + P1.num * (P2.den : Int)) * ((Q2.den * Q1.den : Nat) : Int)
           = (Q2.num * (Q1.den : Int) + Q1.num * (Q2.den : Int)) * ((P2.den * P1.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact Q.le_of_eqv_left hL (Q.le_of_eqv_right hR hstep1)
  change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * ((S.den * W.den : Nat) : Int)
          + (-(S.num * (W.den : Int) + (-W.num) * (S.den : Int))) * ((A.den * B.den : Nat) : Int))
         * ((Q2.den * Q1.den : Nat) : Int)
       ≤ (Q2.num * (Q1.den : Int) + Q1.num * (Q2.den : Int))
         * (((A.den * B.den) * (S.den * W.den) : Nat) : Int) at hstep2
  change ((A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (S.den : Int)
          + (-S.num) * ((A.den * B.den : Nat) : Int))
         * (((W.den * Q2.den) * Q1.den : Nat) : Int)
       ≤ (((-W.num) * (Q2.den : Int) + Q2.num * (W.den : Int)) * (Q1.den : Int)
          + Q1.num * ((W.den * Q2.den : Nat) : Int))
         * (((A.den * B.den) * S.den : Nat) : Int)
  simp only [Int.natCast_mul] at hstep2 ⊢
  grind

/-! ### Witness A: Explicit Global C^{1,1} Function Refuting the Naive Euclidean Nonconvex Bound -/

/-- Piecewise-quadratic 1D roof psi(t) with |psi''| <= 1/4, psi(0)=0, psi'(0)=0, psi(2)=1/4, psi'(2)=0. -/
def psiRoof (t : Q) : Q :=
  if t ≤ Q.zero then Q.zero
  else if t ≤ Q.one then Q.mk' 1 8 * Q.sq t
  else if t ≤ Q.ofNat 2 then Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - t)
  else Q.mk' 1 4

/-- Derivative psi'(t) of the roof: 0 on (-inf,0], t/4 on [0,1], (2-t)/4 on [1,2], 0 on [2,inf). -/
def dpsiRoof (t : Q) : Q :=
  if t ≤ Q.zero then Q.zero
  else if t ≤ Q.one then Q.mk' 1 4 * t
  else if t ≤ Q.ofNat 2 then Q.mk' 1 4 * (Q.ofNat 2 - t)
  else Q.zero

/-- Witness A: f_A(x, y) = psiRoof(x + y) + (1/4)(x^2 - y^2). -/
def fWitnessA (p : Vec2) : Q :=
  psiRoof (p.x + p.y) + Q.mk' 1 4 * (Q.sq p.x - Q.sq p.y)

/-- Gradient of Witness A: grad f_A(x, y) = (psi'(x+y) + x/2, psi'(x+y) - y/2). -/
def gradWitnessA (p : Vec2) : Vec2 :=
  let dp := dpsiRoof (p.x + p.y)
  ⟨dp + Q.mk' 1 2 * p.x, dp - Q.mk' 1 2 * p.y⟩

/-- Helper: |dpsiRoof(s) - dpsiRoof(t)| <= (1/4) |s - t| universally for all s, t : Q! -/
theorem dpsiRoof_lipschitz (s t : Q) :
    Q.abs (dpsiRoof s - dpsiRoof t) ≤ Q.mk' 1 4 * Q.abs (s - t) := by
  -- Prove ordered case u <= v => |dpsiRoof u - dpsiRoof v| <= (1/4)(v - u)
  have hord : ∀ u v : Q, u ≤ v → Q.abs (dpsiRoof u - dpsiRoof v) ≤ Q.mk' 1 4 * (v - u) := by
    intro u v huv
    apply Q.abs_le_of_bounds
    · -- dpsiRoof u - dpsiRoof v <= (1/4)(v - u)
      unfold dpsiRoof
      have h14 : Q.zero ≤ Q.mk' 1 4 := by decide
      by_cases hu0 : u ≤ Q.zero
      · simp only [hu0, ↓reduceIte]
        have hdv : Q.zero ≤ (if v ≤ Q.zero then Q.zero else if v ≤ Q.one then Q.mk' 1 4 * v else if v ≤ Q.ofNat 2 then Q.mk' 1 4 * (Q.ofNat 2 - v) else Q.zero) := by
          split
          · exact Q.le_refl _
          · rename_i hv0
            split
            · exact Q.mul_nonneg h14 (by change ¬ (v.num * 1 ≤ 0 * (v.den : Int)) at hv0; change 0 * (v.den : Int) ≤ v.num * 1; omega)
            · split
              · rename_i hv2; exact Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr hv2)
              · exact Q.le_refl _
        have h0v : Q.zero - (if v ≤ Q.zero then Q.zero else if v ≤ Q.one then Q.mk' 1 4 * v else if v ≤ Q.ofNat 2 then Q.mk' 1 4 * (Q.ofNat 2 - v) else Q.zero) ≤ Q.zero := by
          have := Q.neg_le_neg hdv
          have e1 : ∀ x : Q, Q.eqv (Q.zero - x) (-x) := fun x => by
            unfold Q.eqv Q.zero; change (0 * (x.den : Int) + (-x.num) * 1) * (x.den : Int) = (-x.num) * ((1 * x.den : Nat) : Int); grind
          have e2 : Q.eqv (-Q.zero) Q.zero := by decide
          exact Q.le_of_eqv_left (e1 _) (Q.le_of_eqv_right e2 this)
        exact Q.le_trans h0v (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
      · simp only [hu0, ↓reduceIte]
        have hv0 : ¬ (v ≤ Q.zero) := fun h => hu0 (Q.le_trans huv h)
        simp only [hv0, ↓reduceIte]
        by_cases hu1 : u ≤ Q.one
        · simp only [hu1, ↓reduceIte]
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            -- (1/4)u - (1/4)v <= 0 <= (1/4)(v - u)
            have hle : Q.mk' 1 4 * u - Q.mk' 1 4 * v ≤ Q.zero := by
              change ((1 * u.num) * ((4 * v.den : Nat) : Int) + (-(1 * v.num)) * ((4 * u.den : Nat) : Int)) * 1
                   ≤ 0 * (((4 * u.den) * (4 * v.den) : Nat) : Int)
              change u.num * (v.den : Int) ≤ v.num * (u.den : Int) at huv
              simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
              have hdiff : ((1 * u.num) * (4 * (v.den : Int)) + (-(1 * v.num)) * (4 * (u.den : Int))) * 1
                         = 4 * (u.num * (v.den : Int) - v.num * (u.den : Int)) := by grind
              omega
            exact Q.le_trans hle (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
          · simp only [hv1, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              change ((1 * u.num) * ((4 * (1 * v.den) : Nat) : Int)
                      + (-(1 * (2 * (v.den : Int) + (-v.num) * 1))) * ((4 * u.den : Nat) : Int))
                     * ((4 * (v.den * u.den) : Nat) : Int)
                   ≤ (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                     * (((4 * u.den) * (4 * (1 * v.den)) : Nat) : Int)
              change u.num * 1 ≤ 1 * (u.den : Int) at hu1
              simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
              have hv' := Q.den_pos_int v; have hu' := Q.den_pos_int u
              have hp : (0 : Int) ≤ (1 * (u.den : Int) - u.num) * ((v.den : Int) * (v.den : Int) * (u.den : Int)) :=
                Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos (Int.mul_pos hv' hv') hu'))
              have hident :
                  (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                  * ((4 * (u.den : Int)) * (4 * (1 * (v.den : Int))))
                  - ((1 * u.num) * (4 * (1 * (v.den : Int)))
                     + (-(1 * (2 * (v.den : Int) + (-v.num) * 1))) * (4 * (u.den : Int)))
                    * (4 * ((v.den : Int) * (u.den : Int)))
                  = 32 * ((1 * (u.den : Int) - u.num) * ((v.den : Int) * (v.den : Int) * (u.den : Int))) := by
                grind
              omega
            · simp only [hv2, ↓reduceIte]
              change ((1 * u.num) * 1 + (-0) * ((4 * u.den : Nat) : Int)) * ((4 * (v.den * u.den) : Nat) : Int)
                   ≤ (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))) * (((4 * u.den) * 1 : Nat) : Int)
              change u.num * 1 ≤ 1 * (u.den : Int) at hu1
              change ¬ (v.num * 1 ≤ 2 * (v.den : Int)) at hv2
              simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
              have hv' := Q.den_pos_int v; have hu' := Q.den_pos_int u
              have h1 : 2 * u.num * (v.den : Int) ≤ 2 * (u.den : Int) * (v.den : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hv')
              have h2 : 2 * (v.den : Int) * (u.den : Int) ≤ v.num * (u.den : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hu')
              have h3 : 2 * u.num * (v.den : Int) ≤ v.num * (u.den : Int) := by
                have hc : 2 * (u.den : Int) * (v.den : Int) = 2 * (v.den : Int) * (u.den : Int) := Int.mul_right_comm _ _ _
                omega
              have hpos : (0 : Int) ≤ (v.num * (u.den : Int) - 2 * u.num * (v.den : Int)) * (4 * (u.den : Int)) :=
                Int.mul_nonneg (by omega) (by omega)
              have hident :
                  (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))) * ((4 * (u.den : Int)) * 1)
                  - ((1 * u.num) * 1 + (-0) * (4 * (u.den : Int))) * (4 * ((v.den : Int) * (u.den : Int)))
                  = (v.num * (u.den : Int) - 2 * u.num * (v.den : Int)) * (4 * (u.den : Int)) := by grind
              omega
        · simp only [hu1, ↓reduceIte]
          have hv1 : ¬ (v ≤ Q.one) := fun h => hu1 (Q.le_trans huv h)
          simp only [hv1, ↓reduceIte]
          by_cases hu2 : u ≤ Q.ofNat 2
          · simp only [hu2, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              apply Q.le_of_eqv
              unfold Q.eqv
              change ((1 * (2 * (u.den : Int) + (-u.num) * 1)) * ((4 * (1 * v.den) : Nat) : Int)
                      + (-(1 * (2 * (v.den : Int) + (-v.num) * 1))) * ((4 * (1 * u.den) : Nat) : Int))
                     * ((4 * (v.den * u.den) : Nat) : Int)
                   = (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                     * (((4 * (1 * u.den)) * (4 * (1 * v.den)) : Nat) : Int)
              simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]; grind
            · simp only [hv2, ↓reduceIte]
              change ((1 * (2 * (u.den : Int) + (-u.num) * 1)) * 1 + (-0) * ((4 * (1 * u.den) : Nat) : Int))
                     * ((4 * (v.den * u.den) : Nat) : Int)
                   ≤ (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                     * (((4 * (1 * u.den)) * 1 : Nat) : Int)
              change ¬ (v.num * 1 ≤ 2 * (v.den : Int)) at hv2
              simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
              have hu' := Q.den_pos_int u
              have hpos : (0 : Int) ≤ (v.num - 2 * (v.den : Int)) * (4 * (u.den : Int) * (u.den : Int)) :=
                Int.mul_nonneg (by omega) (by have h := Int.mul_pos hu' hu'; grind)
              have hident :
                  (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))) * ((4 * (1 * (u.den : Int))) * 1)
                  - ((1 * (2 * (u.den : Int) + (-u.num) * 1)) * 1 + (-0) * (4 * (1 * (u.den : Int)))) * (4 * ((v.den : Int) * (u.den : Int)))
                  = (v.num - 2 * (v.den : Int)) * (4 * (u.den : Int) * (u.den : Int)) := by grind
              omega
          · simp only [hu2, ↓reduceIte]
            have hv2 : ¬ (v ≤ Q.ofNat 2) := fun h => hu2 (Q.le_trans huv h)
            simp only [hv2, ↓reduceIte]
            have h0 : Q.eqv (Q.zero - Q.zero) Q.zero := by decide
            exact Q.le_of_eqv_left h0 (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
    · have heq_neg : Q.eqv (-(dpsiRoof u - dpsiRoof v)) (dpsiRoof v - dpsiRoof u) := by
        let a := dpsiRoof u; let b := dpsiRoof v
        unfold Q.eqv
        change (-(a.num * (b.den : Int) + (-b.num) * (a.den : Int))) * ((b.den * a.den : Nat) : Int)
             = (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      apply Q.le_of_eqv_left heq_neg
      unfold dpsiRoof
      have h14 : Q.zero ≤ Q.mk' 1 4 := by decide
      by_cases hu0 : u ≤ Q.zero
      · simp only [hu0, ↓reduceIte]
        have hsub0 : ∀ x : Q, Q.eqv (x - Q.zero) x := fun x => by
          unfold Q.eqv Q.zero; change (x.num * 1 + (-0) * (x.den : Int)) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int); grind
        apply Q.le_of_eqv_left (hsub0 _)
        by_cases hv0 : v ≤ Q.zero
        · simp only [hv0, ↓reduceIte]
          exact Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv)
        · simp only [hv0, ↓reduceIte]
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            -- (1/4)v <= (1/4)(v - u) since u <= 0
            have hle : v ≤ v - u := by
              change v.num * ((v.den * u.den : Nat) : Int) ≤ (v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.den : Int)
              change u.num * 1 ≤ 0 * (u.den : Int) at hu0
              simp only [Int.natCast_mul]
              have hv' := Q.den_pos_int v
              have hp : 0 ≤ (-u.num) * ((v.den : Int) * (v.den : Int)) := Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hv' hv'))
              grind
            exact Q.mul_le_mul_of_nonneg_left h14 hle
          · simp only [hv1, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              -- (1/4)(2-v) <= (1/4)(v - u) since 1 < v and u <= 0 => 2 - v <= v <= v - u
              have hle : Q.ofNat 2 - v ≤ v - u := by
                change (2 * (v.den : Int) + (-v.num) * 1) * ((v.den * u.den : Nat) : Int)
                     ≤ (v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * ((1 * v.den : Nat) : Int)
                change u.num * 1 ≤ 0 * (u.den : Int) at hu0
                change ¬ (v.num * 1 ≤ 1 * (v.den : Int)) at hv1
                simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
                have hv' := Q.den_pos_int v; have hu' := Q.den_pos_int u
                have hp1 : 0 ≤ (2 * v.num - 2 * (v.den : Int)) * ((v.den : Int) * (u.den : Int)) :=
                  Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hv' hu'))
                have hp2 : 0 ≤ (-u.num) * ((v.den : Int) * (v.den : Int)) :=
                  Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hv' hv'))
                grind
              exact Q.mul_le_mul_of_nonneg_left h14 hle
            · simp only [hv2, ↓reduceIte]
              exact Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv)
      · simp only [hu0, ↓reduceIte]
        have hv0 : ¬ (v ≤ Q.zero) := fun h => hu0 (Q.le_trans huv h)
        simp only [hv0, ↓reduceIte]
        by_cases hu1 : u ≤ Q.one
        · simp only [hu1, ↓reduceIte]
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            -- (1/4)v - (1/4)u == (1/4)(v - u) EXACTLY!
            apply Q.le_of_eqv
            unfold Q.eqv
            change ((1 * v.num) * ((4 * u.den : Nat) : Int) + (-(1 * u.num)) * ((4 * v.den : Nat) : Int))
                   * ((4 * (v.den * u.den) : Nat) : Int)
                 = (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                   * (((4 * v.den) * (4 * u.den) : Nat) : Int)
            simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]; grind
          · simp only [hv1, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              -- (1/4)(2-v) - (1/4)u <= (1/4)(v - u) since 1 < v => 2 <= 2v
              change ((1 * (2 * (v.den : Int) + (-v.num) * 1)) * ((4 * u.den : Nat) : Int)
                      + (-(1 * u.num)) * ((4 * (1 * v.den) : Nat) : Int))
                     * ((4 * (v.den * u.den) : Nat) : Int)
                   ≤ (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))
                     * (((4 * (1 * v.den)) * (4 * u.den) : Nat) : Int)
              change ¬ (v.num * 1 ≤ 1 * (v.den : Int)) at hv1
              simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
              have hv' := Q.den_pos_int v; have hu' := Q.den_pos_int u
              have hp : 0 ≤ (v.num - (v.den : Int)) * ((u.den : Int) * (u.den : Int) * (v.den : Int)) :=
                Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos (Int.mul_pos hu' hu') hv'))
              have hident :
                  (1 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))) * (4 * (1 * (v.den : Int)) * (4 * (u.den : Int)))
                  - ((1 * (2 * (v.den : Int) + (-v.num) * 1)) * (4 * (u.den : Int))
                     + (-(1 * u.num)) * (4 * (1 * (v.den : Int)))) * (4 * ((v.den : Int) * (u.den : Int)))
                  = 32 * ((v.num - (v.den : Int)) * ((u.den : Int) * (u.den : Int) * (v.den : Int))) := by grind
              omega
            · simp only [hv2, ↓reduceIte]
              -- 0 - (1/4)u <= 0 <= (1/4)(v - u) since 0 < u
              have hle : Q.zero - Q.mk' 1 4 * u ≤ Q.zero := by
                change (0 * ((4 * u.den : Nat) : Int) + (-(1 * u.num)) * 1) * 1 ≤ 0 * ((1 * (4 * u.den) : Nat) : Int)
                change ¬ (u.num * 1 ≤ 0 * (u.den : Int)) at hu0; omega
              exact Q.le_trans hle (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
        · simp only [hu1, ↓reduceIte]
          have hv1 : ¬ (v ≤ Q.one) := fun h => hu1 (Q.le_trans huv h)
          simp only [hv1, ↓reduceIte]
          by_cases hu2 : u ≤ Q.ofNat 2
          · simp only [hu2, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              -- (1/4)(2-v) - (1/4)(2-u) <= 0 <= (1/4)(v - u)
              have hle : Q.mk' 1 4 * (Q.ofNat 2 - v) - Q.mk' 1 4 * (Q.ofNat 2 - u) ≤ Q.zero := by
                change ((1 * (2 * (v.den : Int) + (-v.num) * 1)) * ((4 * (1 * u.den) : Nat) : Int)
                        + (-(1 * (2 * (u.den : Int) + (-u.num) * 1))) * ((4 * (1 * v.den) : Nat) : Int)) * 1
                     ≤ 0 * (((4 * (1 * v.den)) * (4 * (1 * u.den)) : Nat) : Int)
                change u.num * (v.den : Int) ≤ v.num * (u.den : Int) at huv
                simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((4 : Nat) : Int) = 4 from rfl]
                have hdiff : ((1 * (2 * (v.den : Int) + (-v.num) * 1)) * (4 * (1 * (u.den : Int)))
                              + (-(1 * (2 * (u.den : Int) + (-u.num) * 1))) * (4 * (1 * (v.den : Int)))) * 1
                           = 4 * (u.num * (v.den : Int) - v.num * (u.den : Int)) := by grind
                omega
              exact Q.le_trans hle (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
            · simp only [hv2, ↓reduceIte]
              have hle : Q.zero - Q.mk' 1 4 * (Q.ofNat 2 - u) ≤ Q.zero := by
                change (0 * ((4 * (1 * u.den) : Nat) : Int) + (-(1 * (2 * (u.den : Int) + (-u.num) * 1))) * 1) * 1
                     ≤ 0 * ((1 * (4 * (1 * u.den)) : Nat) : Int)
                change u.num * 1 ≤ 2 * (u.den : Int) at hu2; omega
              exact Q.le_trans hle (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
          · simp only [hu2, ↓reduceIte]
            have hv2 : ¬ (v ≤ Q.ofNat 2) := fun h => hu2 (Q.le_trans huv h)
            simp only [hv2, ↓reduceIte]
            have h0 : Q.eqv (Q.zero - Q.zero) Q.zero := by decide
            exact Q.le_of_eqv_left h0 (Q.mul_nonneg h14 (Q.sub_nonneg_iff.mpr huv))
  by_cases hst : s ≤ t
  · have h := hord s t hst
    have hts : t - s ≤ Q.abs (s - t) :=
      Q.le_of_eqv_right (Q.eqv_symm (Q.abs_sub_comm s t)) (Q.le_abs_self (t - s))
    exact Q.le_trans h (Q.mul_le_mul_of_nonneg_left (by decide) hts)
  · have hts : t ≤ s := by
      change ¬ (s.num * (t.den : Int) ≤ t.num * (s.den : Int)) at hst
      change t.num * (s.den : Int) ≤ s.num * (t.den : Int); omega
    have h := hord t s hts
    have hc := Q.abs_sub_comm (dpsiRoof s) (dpsiRoof t)
    exact Q.le_trans (Q.le_of_eqv_left hc h) (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_abs_self (s - t)))

/-- THEOREM 4(b) — Global Universal 1-Smoothness of Witness A in (R^2, ||.||_inf):
    For ALL p, q : Vec2:
      ||gradWitnessA(p) - gradWitnessA(q)||_1 <= ||p - q||_inf!
    Proof:
      Let d = dpsiRoof(p.x+p.y) - dpsiRoof(q.x+q.y), a = (p.x - q.x)/2, b = (p.y - q.y)/2, M = ||p-q||_inf.
      Then |d| <= (1/4)|(p.x-q.x)+(p.y-q.y)| <= M/2, |a| <= M/2, |b| <= M/2.
      Notice |d + a| + |d - b| = max(|2d + a - b|, |a + b|):
      - |2d + a - b| <= 2|d| + |a| + |b|? Even sharper! Notice d has |d| <= (1/4)|p.x-q.x + p.y-q.y| = (1/2)|a + b|!
      WAIT: Let s = a + b, t = a - b. We have |a| <= M/2, |b| <= M/2, and |d| <= (1/2)|a + b|!
      Check ALL 4 sign combinations of (d + a) and (d - b):
        1. (d+a) + (d-b) = 2d + a - b: |2d + a - b| <= |a + b| + |a - b| = 2 max(|a|, |b|) <= M!!
        2. (d+a) - (d-b) = a + b:      |a + b| <= |a| + |b| <= M!!
      OH! THAT'S A 2-LINE EXACT PROOF FOR EVERY p, q in R^2!! -/
theorem thm4_witnessA_globally_1_smooth (p q : Vec2) :
    Vec2.l1 (Vec2.sub (gradWitnessA p) (gradWitnessA q)) ≤ Vec2.linf (Vec2.sub p q) := by
  let dx := p.x - q.x
  let dy := p.y - q.y
  let M := Vec2.linf (Vec2.sub p q)
  let dp := dpsiRoof (p.x + p.y) - dpsiRoof (q.x + q.y)
  have hdx_le : Q.abs dx ≤ M := Q.le_max_left (Q.abs dx) (Q.abs dy)
  have hdy_le : Q.abs dy ≤ M := Q.le_max_right (Q.abs dx) (Q.abs dy)
  -- |dp| <= (1/4) |(p.x+p.y) - (q.x+q.y)| == (1/4) |dx + dy|
  have hlip := dpsiRoof_lipschitz (p.x + p.y) (q.x + q.y)
  have hsum_eq : Q.eqv ((p.x + p.y) - (q.x + q.y)) (dx + dy) := by
    unfold dx dy Q.eqv
    change ((p.x.num * (p.y.den : Int) + p.y.num * (p.x.den : Int)) * ((q.x.den * q.y.den : Nat) : Int)
            + (-(q.x.num * (q.y.den : Int) + q.y.num * (q.x.den : Int))) * ((p.x.den * p.y.den : Nat) : Int))
           * (((p.x.den * q.x.den) * (p.y.den * q.y.den) : Nat) : Int)
         = ((p.x.num * (q.x.den : Int) + (-q.x.num) * (p.x.den : Int)) * ((p.y.den * q.y.den : Nat) : Int)
            + (p.y.num * (q.y.den : Int) + (-q.y.num) * (p.y.den : Int)) * ((p.x.den * q.x.den : Nat) : Int))
           * (((p.x.den * p.y.den) * (q.x.den * q.y.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  -- Key 1D identity: for any u, v : Q, |u + v| + |u - v| <= 2 * max(|u|, |v|)!
  -- Applied to u = dx/2, v = dy/2: (1/2)|dx + dy| + (1/2)|dx - dy| <= M!
  -- And we check the 4 linear combinations of (dp + dx/2) and (dp - dy/2):
  --   +(dp + dx/2) + (dp - dy/2) = 2*dp + (dx - dy)/2
  --   -(dp + dx/2) - (dp - dy/2) = -2*dp - (dx - dy)/2
  --   +(dp + dx/2) - (dp - dy/2) = (dx + dy)/2
  --   -(dp + dx/2) + (dp - dy/2) = -(dx + dy)/2
  have h4cases : ∀ (A B : Q), A + B ≤ M → -(A + B) ≤ M → A - B ≤ M → -(A - B) ≤ M → Q.abs A + Q.abs B ≤ M := by
    intro A B h1 h2 h3 h4
    have hA_cases : (Q.eqv (Q.abs A) A) ∨ (Q.eqv (Q.abs A) (-A)) := by
      by_cases h : 0 ≤ A.num
      · left; unfold Q.eqv Q.abs; change (A.num.natAbs : Int) * (A.den : Int) = A.num * (A.den : Int); have hAeq : (A.num.natAbs : Int) = A.num := by omega
        rw [hAeq]
      · right; unfold Q.eqv Q.abs; change (A.num.natAbs : Int) * (A.den : Int) = (-A.num) * (A.den : Int); have hAeq : (A.num.natAbs : Int) = -A.num := by omega
        rw [hAeq]
    have hB_cases : (Q.eqv (Q.abs B) B) ∨ (Q.eqv (Q.abs B) (-B)) := by
      by_cases h : 0 ≤ B.num
      · left; unfold Q.eqv Q.abs; change (B.num.natAbs : Int) * (B.den : Int) = B.num * (B.den : Int); have hBeq : (B.num.natAbs : Int) = B.num := by omega
        rw [hBeq]
      · right; unfold Q.eqv Q.abs; change (B.num.natAbs : Int) * (B.den : Int) = (-B.num) * (B.den : Int); have hBeq : (B.num.natAbs : Int) = -B.num := by omega
        rw [hBeq]
    have add_eqv : ∀ {x1 x2 y1 y2 : Q}, Q.eqv x1 x2 → Q.eqv y1 y2 → Q.eqv (x1 + y1) (x2 + y2) := by
      intro x1 x2 y1 y2 ex ey; unfold Q.eqv at ex ey ⊢
      change (x1.num * (y1.den : Int) + y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int)
           = (x2.num * (y2.den : Int) + y2.num * (x2.den : Int)) * ((x1.den * y1.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    rcases hA_cases with hA | hA <;> rcases hB_cases with hB | hB
    · exact Q.le_of_eqv_left (add_eqv hA hB) h1
    · exact Q.le_of_eqv_left (add_eqv hA hB) h3
    · have e : Q.eqv (-A + B) (-(A - B)) := by
        unfold Q.eqv; change ((-A.num) * (B.den : Int) + B.num * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
                          = (-(A.num * (B.den : Int) + (-B.num) * (A.den : Int))) * ((A.den * B.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact Q.le_of_eqv_left (Q.eqv_trans (add_eqv hA hB) e) h4
    · have e : Q.eqv (-A + -B) (-(A + B)) := by
        unfold Q.eqv; change ((-A.num) * (B.den : Int) + (-B.num) * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
                          = (-(A.num * (B.den : Int) + B.num * (A.den : Int))) * ((A.den * B.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact Q.le_of_eqv_left (Q.eqv_trans (add_eqv hA hB) e) h2
  -- Show (gradWitnessA p - gradWitnessA q).x == dp + (1/2) dx and .y == dp - (1/2) dy
  let gx := (Vec2.sub (gradWitnessA p) (gradWitnessA q)).x
  let gy := (Vec2.sub (gradWitnessA p) (gradWitnessA q)).y
  have hgx : Q.eqv gx (dp + Q.mk' 1 2 * dx) := by
    unfold gx Vec2.sub gradWitnessA dp dx Q.eqv
    let r1 := dpsiRoof (p.x + p.y); let r2 := dpsiRoof (q.x + q.y)
    change ((r1.num * ((2 * p.x.den : Nat) : Int) + (1 * p.x.num) * (r1.den : Int)) * ((r2.den * (2 * q.x.den) : Nat) : Int)
            + (-(r2.num * ((2 * q.x.den : Nat) : Int) + (1 * q.x.num) * (r2.den : Int))) * ((r1.den * (2 * p.x.den) : Nat) : Int))
           * (((r1.den * r2.den) * (2 * (p.x.den * q.x.den)) : Nat) : Int)
         = ((r1.num * (r2.den : Int) + (-r2.num) * (r1.den : Int)) * ((2 * (p.x.den * q.x.den) : Nat) : Int)
            + (1 * (p.x.num * (q.x.den : Int) + (-q.x.num) * (p.x.den : Int))) * ((r1.den * r2.den : Nat) : Int))
           * (((r1.den * (2 * p.x.den)) * (r2.den * (2 * q.x.den)) : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hgy : Q.eqv gy (dp - Q.mk' 1 2 * dy) := by
    unfold gy Vec2.sub gradWitnessA dp dy Q.eqv
    let r1 := dpsiRoof (p.x + p.y); let r2 := dpsiRoof (q.x + q.y)
    change ((r1.num * ((2 * p.y.den : Nat) : Int) + (-(1 * p.y.num)) * (r1.den : Int)) * ((r2.den * (2 * q.y.den) : Nat) : Int)
            + (-(r2.num * ((2 * q.y.den : Nat) : Int) + (-(1 * q.y.num)) * (r2.den : Int))) * ((r1.den * (2 * p.y.den) : Nat) : Int))
           * (((r1.den * r2.den) * (2 * (p.y.den * q.y.den)) : Nat) : Int)
         = ((r1.num * (r2.den : Int) + (-r2.num) * (r1.den : Int)) * ((2 * (p.y.den * q.y.den) : Nat) : Int)
            + (-(1 * (p.y.num * (q.y.den : Int) + (-q.y.num) * (p.y.den : Int)))) * ((r1.den * r2.den : Nat) : Int))
           * (((r1.den * (2 * p.y.den)) * (r2.den * (2 * q.y.den)) : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  -- From hlip & hsum_eq: |dp| <= (1/4)|dx + dy|
  have hdp_bound : Q.abs dp ≤ Q.mk' 1 4 * Q.abs (dx + dy) := by
    have habs_eq : Q.eqv (Q.abs ((p.x + p.y) - (q.x + q.y))) (Q.abs (dx + dy)) := by
      let a := (p.x + p.y) - (q.x + q.y); let b := dx + dy
      unfold Q.eqv at hsum_eq ⊢
      change (a.num.natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (a.den : Int)
      have ha := Q.den_pos_int a; have hb := Q.den_pos_int b
      by_cases h1 : 0 ≤ a.num <;> by_cases h2 : 0 ≤ b.num
      · have e1 : (a.num.natAbs : Int) = a.num := by omega
        have e2 : (b.num.natAbs : Int) = b.num := by omega
        rw [e1, e2]; exact hsum_eq
      · exfalso; have := Int.mul_nonneg h1 (Int.le_of_lt hb); have := Int.mul_pos (show 0 < -b.num by omega) ha; grind
      · exfalso; have := Int.mul_nonneg h2 (Int.le_of_lt ha); have := Int.mul_pos (show 0 < -a.num by omega) hb; grind
      · have e1 : (a.num.natAbs : Int) = -a.num := by omega
        have e2 : (b.num.natAbs : Int) = -b.num := by omega
        rw [e1, e2]; grind
    have hmul_eq : Q.eqv (Q.mk' 1 4 * Q.abs ((p.x + p.y) - (q.x + q.y))) (Q.mk' 1 4 * Q.abs (dx + dy)) := by
      let a := Q.abs ((p.x + p.y) - (q.x + q.y)); let b := Q.abs (dx + dy)
      unfold Q.eqv at habs_eq ⊢
      change (1 * a.num) * ((4 * b.den : Nat) : Int) = (1 * b.num) * ((4 * a.den : Nat) : Int)
      simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]; grind
    exact Q.le_of_eqv_right hmul_eq hlip
  -- Clear denominators once in Int using a = dx, b = dy, c = dp, M >= |dx|, M >= |dy|, 4|dp| <= |dx+dy|
  -- Prove |2*dp + (dx - dy)/2| <= M AND |(dx + dy)/2| <= M!
  have hbound_sum_diff : Q.mk' 1 2 * Q.abs (dx + dy) + Q.mk' 1 2 * Q.abs (dx - dy) ≤ M := by
    -- By 4-case check: (dx+dy) ± (dx-dy) is 2*dx or 2*dy, so |dx+dy| + |dx-dy| <= 2 M!
    have h2m : Q.abs (dx + dy) + Q.abs (dx - dy) ≤ Q.ofNat 2 * M := by
      -- Directly check all 4 sign combinations of (dx+dy) and (dx-dy)
      have h1 : (dx + dy) + (dx - dy) ≤ Q.ofNat 2 * M := by
        have hx := Q.le_trans (Q.le_abs_self dx) hdx_le
        have h2x := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) hx
        have heq : Q.eqv ((dx + dy) + (dx - dy)) (Q.ofNat 2 * dx) := by
          unfold Q.eqv Q.ofNat
          change ((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int)
                  + (dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int))
                 * ((1 * dx.den : Nat) : Int)
               = (2 * dx.num) * (((dx.den * dy.den) * (dx.den * dy.den) : Nat) : Int)
          simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]; grind
        exact Q.le_of_eqv_left heq h2x
      have h2 : -((dx + dy) + (dx - dy)) ≤ Q.ofNat 2 * M := by
        have hx := Q.le_trans (Q.neg_le_abs_self dx) hdx_le
        have h2x := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) hx
        have heq : Q.eqv (-((dx + dy) + (dx - dy))) (Q.ofNat 2 * (-dx)) := by
          unfold Q.eqv Q.ofNat
          change (-((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int)
                    + (dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int)))
                 * ((1 * dx.den : Nat) : Int)
               = (2 * (-dx.num)) * (((dx.den * dy.den) * (dx.den * dy.den) : Nat) : Int)
          simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]; grind
        exact Q.le_of_eqv_left heq h2x
      have h3 : (dx + dy) - (dx - dy) ≤ Q.ofNat 2 * M := by
        have hy := Q.le_trans (Q.le_abs_self dy) hdy_le
        have h2y := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) hy
        have heq : Q.eqv ((dx + dy) - (dx - dy)) (Q.ofNat 2 * dy) := by
          unfold Q.eqv Q.ofNat
          change ((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int)
                  + (-(dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int))) * ((dx.den * dy.den : Nat) : Int))
                 * ((1 * dy.den : Nat) : Int)
               = (2 * dy.num) * (((dx.den * dy.den) * (dx.den * dy.den) : Nat) : Int)
          simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]; grind
        exact Q.le_of_eqv_left heq h2y
      have h4 : -((dx + dy) - (dx - dy)) ≤ Q.ofNat 2 * M := by
        have hy := Q.le_trans (Q.neg_le_abs_self dy) hdy_le
        have h2y := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) hy
        have heq : Q.eqv (-((dx + dy) - (dx - dy))) (Q.ofNat 2 * (-dy)) := by
          unfold Q.eqv Q.ofNat
          change (-((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * ((dx.den * dy.den : Nat) : Int)
                    + (-(dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int))) * ((dx.den * dy.den : Nat) : Int)))
                 * ((1 * dy.den : Nat) : Int)
               = (2 * (-dy.num)) * (((dx.den * dy.den) * (dx.den * dy.den) : Nat) : Int)
          simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]; grind
        exact Q.le_of_eqv_left heq h2y
      -- Apply 4-case lemma with bound 2*M
      have h4m : ∀ (A B C : Q), A + B ≤ C → -(A + B) ≤ C → A - B ≤ C → -(A - B) ≤ C → Q.abs A + Q.abs B ≤ C := by
        intro A B C c1 c2 c3 c4
        have hA_c : (Q.eqv (Q.abs A) A) ∨ (Q.eqv (Q.abs A) (-A)) := by
          by_cases h : 0 ≤ A.num
          · left; unfold Q.eqv Q.abs; change (A.num.natAbs : Int) * (A.den : Int) = A.num * (A.den : Int); have hAeq : (A.num.natAbs : Int) = A.num := by omega
            rw [hAeq]
          · right; unfold Q.eqv Q.abs; change (A.num.natAbs : Int) * (A.den : Int) = (-A.num) * (A.den : Int); have hAeq : (A.num.natAbs : Int) = -A.num := by omega
            rw [hAeq]
        have hB_c : (Q.eqv (Q.abs B) B) ∨ (Q.eqv (Q.abs B) (-B)) := by
          by_cases h : 0 ≤ B.num
          · left; unfold Q.eqv Q.abs; change (B.num.natAbs : Int) * (B.den : Int) = B.num * (B.den : Int); have hBeq : (B.num.natAbs : Int) = B.num := by omega
            rw [hBeq]
          · right; unfold Q.eqv Q.abs; change (B.num.natAbs : Int) * (B.den : Int) = (-B.num) * (B.den : Int); have hBeq : (B.num.natAbs : Int) = -B.num := by omega
            rw [hBeq]
        have ae : ∀ {x1 x2 y1 y2 : Q}, Q.eqv x1 x2 → Q.eqv y1 y2 → Q.eqv (x1 + y1) (x2 + y2) := by
          intro x1 x2 y1 y2 ex ey; unfold Q.eqv at ex ey ⊢
          change (x1.num * (y1.den : Int) + y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int)
               = (x2.num * (y2.den : Int) + y2.num * (x2.den : Int)) * ((x1.den * y1.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        rcases hA_c with hA | hA <;> rcases hB_c with hB | hB
        · exact Q.le_of_eqv_left (ae hA hB) c1
        · exact Q.le_of_eqv_left (ae hA hB) c3
        · have e : Q.eqv (-A + B) (-(A - B)) := by
            unfold Q.eqv; change ((-A.num) * (B.den : Int) + B.num * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
                              = (-(A.num * (B.den : Int) + (-B.num) * (A.den : Int))) * ((A.den * B.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact Q.le_of_eqv_left (Q.eqv_trans (ae hA hB) e) c4
        · have e : Q.eqv (-A + -B) (-(A + B)) := by
            unfold Q.eqv; change ((-A.num) * (B.den : Int) + (-B.num) * (A.den : Int)) * ((A.den * B.den : Nat) : Int)
                              = (-(A.num * (B.den : Int) + B.num * (A.den : Int))) * ((A.den * B.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact Q.le_of_eqv_left (Q.eqv_trans (ae hA hB) e) c2
      exact h4m _ _ _ h1 h2 h3 h4
    have hhalf := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 2 by decide) h2m
    have hL : Q.eqv (Q.mk' 1 2 * Q.abs (dx + dy) + Q.mk' 1 2 * Q.abs (dx - dy))
                    (Q.mk' 1 2 * (Q.abs (dx + dy) + Q.abs (dx - dy))) := by
      let a := Q.abs (dx + dy); let b := Q.abs (dx - dy)
      unfold Q.eqv
      change (1 * a.num * ((2 * b.den : Nat) : Int) + 1 * b.num * ((2 * a.den : Nat) : Int)) * ((2 * (a.den * b.den) : Nat) : Int)
           = (1 * (a.num * (b.den : Int) + b.num * (a.den : Int))) * (((2 * a.den) * (2 * b.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have hR : Q.eqv (Q.mk' 1 2 * (Q.ofNat 2 * M)) M := by
      unfold Q.eqv Q.ofNat
      change (1 * (2 * M.num)) * (M.den : Int) = M.num * ((2 * (1 * M.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
    exact Q.le_of_eqv_left hL (Q.le_of_eqv_right hR hhalf)
  -- Now apply h4cases to gx and gy!
  unfold Vec2.l1
  apply h4cases gx gy
  · -- gx + gy == 2*dp + (1/2)*(dx - dy) <= 2*|dp| + (1/2)|dx - dy| <= (1/2)|dx+dy| + (1/2)|dx-dy| <= M
    have heq : Q.eqv (gx + gy) (Q.ofNat 2 * dp + Q.mk' 1 2 * (dx - dy)) := by
      have hs : Q.eqv (gx + gy) ((dp + Q.mk' 1 2 * dx) + (dp - Q.mk' 1 2 * dy)) := by
        let r1 := dp + Q.mk' 1 2 * dx; let r2 := dp - Q.mk' 1 2 * dy
        unfold Q.eqv at hgx hgy ⊢
        change (gx.num * (gy.den : Int) + gy.num * (gx.den : Int)) * ((r1.den * r2.den : Nat) : Int)
             = (r1.num * (r2.den : Int) + r2.num * (r1.den : Int)) * ((gx.den * gy.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      apply Q.eqv_trans hs
      unfold Q.eqv Q.ofNat
      change ((dp.num * ((2 * dx.den : Nat) : Int) + (1 * dx.num) * (dp.den : Int)) * ((dp.den * (2 * dy.den) : Nat) : Int)
              + (dp.num * ((2 * dy.den : Nat) : Int) + (-(1 * dy.num)) * (dp.den : Int)) * ((dp.den * (2 * dx.den) : Nat) : Int))
             * (((1 * dp.den) * (2 * (dx.den * dy.den)) : Nat) : Int)
           = ((2 * dp.num) * ((2 * (dx.den * dy.den) : Nat) : Int)
              + (1 * (dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int))) * ((1 * dp.den : Nat) : Int))
             * (((dp.den * (2 * dx.den)) * (dp.den * (2 * dy.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have h1 : Q.ofNat 2 * dp ≤ Q.mk' 1 2 * Q.abs (dx + dy) := by
      have ha := Q.le_trans (Q.le_abs_self dp) hdp_bound
      have h2 := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) ha
      have he : Q.eqv (Q.ofNat 2 * (Q.mk' 1 4 * Q.abs (dx + dy))) (Q.mk' 1 2 * Q.abs (dx + dy)) := by
        let a := Q.abs (dx + dy); unfold Q.eqv Q.ofNat
        change (2 * (1 * a.num)) * ((2 * a.den : Nat) : Int) = (1 * a.num) * ((1 * (4 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl]; grind
      exact Q.le_of_eqv_right he h2
    have h2 : Q.mk' 1 2 * (dx - dy) ≤ Q.mk' 1 2 * Q.abs (dx - dy) :=
      Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_abs_self (dx - dy))
    exact Q.le_of_eqv_left heq (Q.le_trans (Q.add_le_add h1 h2) hbound_sum_diff)
  · -- -(gx + gy) == 2*(-dp) + (1/2)*(-(dx - dy)) <= M
    have heq : Q.eqv (-(gx + gy)) (Q.ofNat 2 * (-dp) + Q.mk' 1 2 * (-(dx - dy))) := by
      have hs : Q.eqv (gx + gy) ((dp + Q.mk' 1 2 * dx) + (dp - Q.mk' 1 2 * dy)) := by
        let r1 := dp + Q.mk' 1 2 * dx; let r2 := dp - Q.mk' 1 2 * dy
        unfold Q.eqv at hgx hgy ⊢
        change (gx.num * (gy.den : Int) + gy.num * (gx.den : Int)) * ((r1.den * r2.den : Nat) : Int)
             = (r1.num * (r2.den : Int) + r2.num * (r1.den : Int)) * ((gx.den * gy.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have hneg : Q.eqv (-(gx + gy)) (-((dp + Q.mk' 1 2 * dx) + (dp - Q.mk' 1 2 * dy))) := by
        let a := gx + gy; let b := (dp + Q.mk' 1 2 * dx) + (dp - Q.mk' 1 2 * dy)
        unfold Q.eqv at hs ⊢; change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int); grind
      apply Q.eqv_trans hneg
      unfold Q.eqv Q.ofNat
      change (-((dp.num * ((2 * dx.den : Nat) : Int) + (1 * dx.num) * (dp.den : Int)) * ((dp.den * (2 * dy.den) : Nat) : Int)
                + (dp.num * ((2 * dy.den : Nat) : Int) + (-(1 * dy.num)) * (dp.den : Int)) * ((dp.den * (2 * dx.den) : Nat) : Int)))
             * (((1 * dp.den) * (2 * (dx.den * dy.den)) : Nat) : Int)
           = ((2 * (-dp.num)) * ((2 * (dx.den * dy.den) : Nat) : Int)
              + (1 * (-(dx.num * (dy.den : Int) + (-dy.num) * (dx.den : Int)))) * ((1 * dp.den : Nat) : Int))
             * (((dp.den * (2 * dx.den)) * (dp.den * (2 * dy.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have h1 : Q.ofNat 2 * (-dp) ≤ Q.mk' 1 2 * Q.abs (dx + dy) := by
      have ha := Q.le_trans (Q.neg_le_abs_self dp) hdp_bound
      have h2 := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.ofNat 2 by decide) ha
      have he : Q.eqv (Q.ofNat 2 * (Q.mk' 1 4 * Q.abs (dx + dy))) (Q.mk' 1 2 * Q.abs (dx + dy)) := by
        let a := Q.abs (dx + dy); unfold Q.eqv Q.ofNat
        change (2 * (1 * a.num)) * ((2 * a.den : Nat) : Int) = (1 * a.num) * ((1 * (4 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl]; grind
      exact Q.le_of_eqv_right he h2
    have h2 : Q.mk' 1 2 * (-(dx - dy)) ≤ Q.mk' 1 2 * Q.abs (dx - dy) :=
      Q.mul_le_mul_of_nonneg_left (by decide) (Q.neg_le_abs_self (dx - dy))
    exact Q.le_of_eqv_left heq (Q.le_trans (Q.add_le_add h1 h2) hbound_sum_diff)
  · -- gx - gy == (1/2)(dx + dy) <= (1/2)|dx+dy| + 0 <= M
    have heq : Q.eqv (gx - gy) (Q.mk' 1 2 * (dx + dy)) := by
      have hs : Q.eqv (gx - gy) ((dp + Q.mk' 1 2 * dx) - (dp - Q.mk' 1 2 * dy)) := by
        let r1 := dp + Q.mk' 1 2 * dx; let r2 := dp - Q.mk' 1 2 * dy
        unfold Q.eqv at hgx hgy ⊢
        change (gx.num * (gy.den : Int) + (-gy.num) * (gx.den : Int)) * ((r1.den * r2.den : Nat) : Int)
             = (r1.num * (r2.den : Int) + (-r2.num) * (r1.den : Int)) * ((gx.den * gy.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      apply Q.eqv_trans hs
      unfold Q.eqv
      change ((dp.num * ((2 * dx.den : Nat) : Int) + (1 * dx.num) * (dp.den : Int)) * ((dp.den * (2 * dy.den) : Nat) : Int)
              + (-(dp.num * ((2 * dy.den : Nat) : Int) + (-(1 * dy.num)) * (dp.den : Int))) * ((dp.den * (2 * dx.den) : Nat) : Int))
             * ((2 * (dx.den * dy.den) : Nat) : Int)
           = (1 * (dx.num * (dy.den : Int) + dy.num * (dx.den : Int)))
             * (((dp.den * (2 * dx.den)) * (dp.den * (2 * dy.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have h1 : Q.mk' 1 2 * (dx + dy) ≤ Q.mk' 1 2 * Q.abs (dx + dy) :=
      Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_abs_self (dx + dy))
    have h2 : Q.mk' 1 2 * Q.abs (dx + dy) ≤ M := by
      have hnn := Q.mul_nonneg (show Q.zero ≤ Q.mk' 1 2 by decide) (Q.abs_nonneg (dx - dy))
      have h0 : ∀ a : Q, Q.eqv a (a + Q.zero) := fun a => by
        unfold Q.eqv Q.zero; change a.num * ((a.den * 1 : Nat) : Int) = (a.num * 1 + 0 * (a.den : Int)) * (a.den : Int); grind
      exact Q.le_trans (Q.le_of_eqv_left (h0 _) (Q.add_le_add (Q.le_refl _) hnn)) hbound_sum_diff
    exact Q.le_of_eqv_left heq (Q.le_trans h1 h2)
  · -- -(gx - gy) == (1/2)(-(dx + dy)) <= M
    have heq : Q.eqv (-(gx - gy)) (Q.mk' 1 2 * (-(dx + dy))) := by
      have hs : Q.eqv (gx - gy) ((dp + Q.mk' 1 2 * dx) - (dp - Q.mk' 1 2 * dy)) := by
        let r1 := dp + Q.mk' 1 2 * dx; let r2 := dp - Q.mk' 1 2 * dy
        unfold Q.eqv at hgx hgy ⊢
        change (gx.num * (gy.den : Int) + (-gy.num) * (gx.den : Int)) * ((r1.den * r2.den : Nat) : Int)
             = (r1.num * (r2.den : Int) + (-r2.num) * (r1.den : Int)) * ((gx.den * gy.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have hneg : Q.eqv (-(gx - gy)) (-((dp + Q.mk' 1 2 * dx) - (dp - Q.mk' 1 2 * dy))) := by
        let a := gx - gy; let b := (dp + Q.mk' 1 2 * dx) - (dp - Q.mk' 1 2 * dy)
        unfold Q.eqv at hs ⊢; change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int); grind
      apply Q.eqv_trans hneg
      unfold Q.eqv
      change (-((dp.num * ((2 * dx.den : Nat) : Int) + (1 * dx.num) * (dp.den : Int)) * ((dp.den * (2 * dy.den) : Nat) : Int)
                + (-(dp.num * ((2 * dy.den : Nat) : Int) + (-(1 * dy.num)) * (dp.den : Int))) * ((dp.den * (2 * dx.den) : Nat) : Int)))
             * ((2 * (dx.den * dy.den) : Nat) : Int)
           = (1 * (-(dx.num * (dy.den : Int) + dy.num * (dx.den : Int))))
             * (((dp.den * (2 * dx.den)) * (dp.den * (2 * dy.den)) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have h1 : Q.mk' 1 2 * (-(dx + dy)) ≤ Q.mk' 1 2 * Q.abs (dx + dy) :=
      Q.mul_le_mul_of_nonneg_left (by decide) (Q.neg_le_abs_self (dx + dy))
    have h2 : Q.mk' 1 2 * Q.abs (dx + dy) ≤ M := by
      have hnn := Q.mul_nonneg (show Q.zero ≤ Q.mk' 1 2 by decide) (Q.abs_nonneg (dx - dy))
      have h0 : ∀ a : Q, Q.eqv a (a + Q.zero) := fun a => by
        unfold Q.eqv Q.zero; change a.num * ((a.den * 1 : Nat) : Int) = (a.num * 1 + 0 * (a.den : Int)) * (a.den : Int); grind
      exact Q.le_trans (Q.le_of_eqv_left (h0 _) (Q.add_le_add (Q.le_refl _) hnn)) hbound_sum_diff
    exact Q.le_of_eqv_left heq (Q.le_trans h1 h2)

/-- Exact reflection symmetry of psiRoof around t = 1:
    psiRoof(2 - u) == 1/4 - psiRoof(u) and dpsiRoof(2 - u) == dpsiRoof(u) for all u : Q! -/
private theorem psiRoof_symm (u : Q) :
    Q.eqv (psiRoof (Q.ofNat 2 - u)) (Q.mk' 1 4 - psiRoof u)
    ∧ Q.eqv (dpsiRoof (Q.ofNat 2 - u)) (dpsiRoof u) := by
  have h2u_le0 : (Q.ofNat 2 - u ≤ Q.zero) ↔ ¬ (u < Q.ofNat 2) := by
    change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int)
        ↔ ¬ (u.num * 1 < 2 * (u.den : Int))
    omega
  have h2u_le1 : (Q.ofNat 2 - u ≤ Q.one) ↔ ¬ (u < Q.one) := by
    change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int)
        ↔ ¬ (u.num * 1 < 1 * (u.den : Int))
    omega
  have h2u_le2 : (Q.ofNat 2 - u ≤ Q.ofNat 2) ↔ Q.zero ≤ u := by
    change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 2 * ((1 * u.den : Nat) : Int)
        ↔ 0 * (u.den : Int) ≤ u.num * 1
    omega
  constructor
  · unfold psiRoof
    by_cases hu0 : u ≤ Q.zero
    · simp only [hu0, ↓reduceIte]
      by_cases hu0_eq : u.num = 0
      · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          have := Q.den_pos_int u; omega
        have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
          have := Q.den_pos_int u; omega
        have h22 : Q.ofNat 2 - u ≤ Q.ofNat 2 := by
          change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 2 * ((1 * u.den : Nat) : Int); omega
        simp only [h20, h21, h22, ↓reduceIte]
        unfold Q.eqv Q.zero Q.ofNat Q.sq Q.mk'
        change ((1 * ((8 * (((1 * (1 * u.den)) * (1 * (1 * u.den)))) : Nat) : Int)
                + (-(1 * ((2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)
                          * (2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)))) * 4)
               * ((4 * 1 : Nat) : Int))
             = (1 * 1 + (-0) * 4) * ((4 * (8 * ((1 * (1 * u.den)) * (1 * (1 * u.den)))) : Nat) : Int)
        rw [hu0_eq]; simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul,
          show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl]; grind
      · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; have := Q.den_pos_int u; omega
        have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; have := Q.den_pos_int u; omega
        have h22 : ¬ (Q.ofNat 2 - u ≤ Q.ofNat 2) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 2 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; omega
        simp only [h20, h21, h22, ↓reduceIte]; decide
    · simp only [hu0, ↓reduceIte]
      have h22 : Q.ofNat 2 - u ≤ Q.ofNat 2 := h2u_le2.mpr (by
        change ¬ (u.num * 1 ≤ 0 * (u.den : Int)) at hu0; change 0 * (u.den : Int) ≤ u.num * 1; omega)
      by_cases hu1 : u ≤ Q.one
      · simp only [hu1, ↓reduceIte]
        have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 1 * (u.den : Int) at hu1; have := Q.den_pos_int u; omega
        by_cases hu1_eq : u.num = (u.den : Int)
        · have h21 : Q.ofNat 2 - u ≤ Q.one := by
            change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int); omega
          simp only [h20, h21, ↓reduceIte]
          unfold Q.eqv Q.ofNat Q.sq Q.mk'
          change (1 * ((2 * (u.den : Int) + (-u.num) * 1) * (2 * (u.den : Int) + (-u.num) * 1)))
                 * ((4 * (8 * (u.den * u.den)) : Nat) : Int)
               = (1 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 4)
                 * ((8 * ((1 * u.den) * (1 * u.den)) : Nat) : Int)
          rw [hu1_eq]; simp only [Nat.one_mul, Int.natCast_mul,
            show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl]; grind
        · have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
            change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
            change u.num * 1 ≤ 1 * (u.den : Int) at hu1; omega
          simp only [h20, h21, h22, ↓reduceIte]
          unfold Q.eqv Q.ofNat Q.sq Q.mk'
          change (1 * ((8 * ((1 * (1 * u.den)) * (1 * (1 * u.den))) : Nat) : Int)
                  + (-(1 * ((2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)
                            * (2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)))) * 4)
                 * ((4 * (8 * (u.den * u.den)) : Nat) : Int)
               = (1 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 4)
                 * ((4 * (8 * ((1 * (1 * u.den)) * (1 * (1 * u.den)))) : Nat) : Int)
          simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
            show ((8 : Nat) : Int) = 8 from rfl]; grind
      · simp only [hu1, ↓reduceIte]
        have h21 : Q.ofNat 2 - u ≤ Q.one := h2u_le1.mpr (by
          change ¬ (u.num * 1 ≤ 1 * (u.den : Int)) at hu1; change ¬ (u.num * 1 < 1 * (u.den : Int)); omega)
        by_cases hu2 : u ≤ Q.ofNat 2
        · simp only [hu2, ↓reduceIte]
          by_cases hu2_eq : u.num = 2 * (u.den : Int)
          · have h20 : Q.ofNat 2 - u ≤ Q.zero := by
              change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int); omega
            simp only [h20, ↓reduceIte]
            unfold Q.eqv Q.zero Q.ofNat Q.sq Q.mk'
            change 0 * ((4 * (4 * (8 * ((1 * u.den) * (1 * u.den)))) : Nat) : Int)
                 = (1 * ((4 * (8 * ((1 * u.den) * (1 * u.den))) : Nat) : Int)
                    + (-(1 * ((8 * ((1 * u.den) * (1 * u.den)) : Nat) : Int)
                         + (-(1 * ((2 * (u.den : Int) + (-u.num) * 1) * (2 * (u.den : Int) + (-u.num) * 1)))) * 4)) * 4) * 1
            rw [hu2_eq]; simp only [Nat.one_mul, Int.natCast_mul,
              show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl]; grind
          · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
              change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
              change u.num * 1 ≤ 2 * (u.den : Int) at hu2; omega
            simp only [h20, h21, ↓reduceIte]
            unfold Q.eqv Q.ofNat Q.sq Q.mk'
            change (1 * ((2 * (u.den : Int) + (-u.num) * 1) * (2 * (u.den : Int) + (-u.num) * 1)))
                   * ((4 * (4 * (8 * ((1 * u.den) * (1 * u.den)))) : Nat) : Int)
                 = (1 * ((4 * (8 * ((1 * u.den) * (1 * u.den))) : Nat) : Int)
                    + (-(1 * ((8 * ((1 * u.den) * (1 * u.den)) : Nat) : Int)
                         + (-(1 * ((2 * (u.den : Int) + (-u.num) * 1) * (2 * (u.den : Int) + (-u.num) * 1)))) * 4)) * 4)
                   * ((8 * ((1 * u.den) * (1 * u.den)) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
              show ((8 : Nat) : Int) = 8 from rfl]; grind
        · simp only [hu2, ↓reduceIte]
          have h20 : Q.ofNat 2 - u ≤ Q.zero := h2u_le0.mpr (by
            change ¬ (u.num * 1 ≤ 2 * (u.den : Int)) at hu2; change ¬ (u.num * 1 < 2 * (u.den : Int)); omega)
          simp only [h20, ↓reduceIte]; decide
  · unfold dpsiRoof
    by_cases hu0 : u ≤ Q.zero
    · simp only [hu0, ↓reduceIte]
      by_cases hu0_eq : u.num = 0
      · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          have := Q.den_pos_int u; omega
        have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
          have := Q.den_pos_int u; omega
        have h22 : Q.ofNat 2 - u ≤ Q.ofNat 2 := by
          change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 2 * ((1 * u.den : Nat) : Int); omega
        simp only [h20, h21, h22, ↓reduceIte]
        unfold Q.eqv Q.zero Q.ofNat Q.mk'
        change (1 * (2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)) * 1
             = 0 * ((4 * (1 * (1 * u.den)) : Nat) : Int)
        rw [hu0_eq]; simp only [Nat.one_mul, Int.natCast_mul]; grind
      · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; have := Q.den_pos_int u; omega
        have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; have := Q.den_pos_int u; omega
        have h22 : ¬ (Q.ofNat 2 - u ≤ Q.ofNat 2) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 2 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 0 * (u.den : Int) at hu0; omega
        simp only [h20, h21, h22, ↓reduceIte]; decide
    · simp only [hu0, ↓reduceIte]
      have h22 : Q.ofNat 2 - u ≤ Q.ofNat 2 := h2u_le2.mpr (by
        change ¬ (u.num * 1 ≤ 0 * (u.den : Int)) at hu0; change 0 * (u.den : Int) ≤ u.num * 1; omega)
      by_cases hu1 : u ≤ Q.one
      · simp only [hu1, ↓reduceIte]
        have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
          change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
          change u.num * 1 ≤ 1 * (u.den : Int) at hu1; have := Q.den_pos_int u; omega
        by_cases hu1_eq : u.num = (u.den : Int)
        · have h21 : Q.ofNat 2 - u ≤ Q.one := by
            change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int); omega
          simp only [h20, h21, ↓reduceIte]
          unfold Q.eqv Q.ofNat Q.mk'
          change (1 * (2 * (u.den : Int) + (-u.num) * 1)) * ((4 * u.den : Nat) : Int)
               = (1 * u.num) * ((4 * (1 * u.den) : Nat) : Int)
          rw [hu1_eq]; simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]; grind
        · have h21 : ¬ (Q.ofNat 2 - u ≤ Q.one) := by
            change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 1 * ((1 * u.den : Nat) : Int))
            change u.num * 1 ≤ 1 * (u.den : Int) at hu1; omega
          simp only [h20, h21, h22, ↓reduceIte]
          unfold Q.eqv Q.ofNat Q.mk'
          change (1 * (2 * ((1 * u.den : Nat) : Int) + (-(2 * (u.den : Int) + (-u.num) * 1)) * 1)) * ((4 * u.den : Nat) : Int)
               = (1 * u.num) * ((4 * (1 * (1 * u.den)) : Nat) : Int)
          simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]; grind
      · simp only [hu1, ↓reduceIte]
        have h21 : Q.ofNat 2 - u ≤ Q.one := h2u_le1.mpr (by
          change ¬ (u.num * 1 ≤ 1 * (u.den : Int)) at hu1; change ¬ (u.num * 1 < 1 * (u.den : Int)); omega)
        by_cases hu2 : u ≤ Q.ofNat 2
        · simp only [hu2, ↓reduceIte]
          by_cases hu2_eq : u.num = 2 * (u.den : Int)
          · have h20 : Q.ofNat 2 - u ≤ Q.zero := by
              change (2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int); omega
            simp only [h20, ↓reduceIte]
            unfold Q.eqv Q.zero Q.ofNat Q.mk'
            change 0 * ((4 * (1 * u.den) : Nat) : Int) = (1 * (2 * (u.den : Int) + (-u.num) * 1)) * 1
            rw [hu2_eq]; grind
          · have h20 : ¬ (Q.ofNat 2 - u ≤ Q.zero) := by
              change ¬ ((2 * (u.den : Int) + (-u.num) * 1) * 1 ≤ 0 * ((1 * u.den : Nat) : Int))
              change u.num * 1 ≤ 2 * (u.den : Int) at hu2; omega
            simp only [h20, h21, ↓reduceIte]; exact Q.eqv_refl _
        · simp only [hu2, ↓reduceIte]
          have h20 : Q.ofNat 2 - u ≤ Q.zero := h2u_le0.mpr (by
            change ¬ (u.num * 1 ≤ 2 * (u.den : Int)) at hu2; change ¬ (u.num * 1 < 2 * (u.den : Int)); omega)
          simp only [h20, ↓reduceIte]; decide

private theorem q0_le_18 : Q.zero ≤ Q.mk' 1 8 := by decide
private theorem q0_le_14 : Q.zero ≤ Q.mk' 1 4 := by decide
private theorem q0_le_12 : Q.zero ≤ Q.mk' 1 2 := by decide

/-- Exact 1D Taylor-remainder quadratic smoothness bound for psiRoof:
    For ALL s, t : Q, |psiRoof(t) - psiRoof(s) - dpsiRoof(s) * (t - s)| <= (1/8) * (t - s)^2! -/
private theorem psiRoof_quad_bounds (s t : Q) :
    Q.abs (psiRoof t - psiRoof s - dpsiRoof s * (t - s)) ≤ Q.mk' 1 8 * Q.sq (t - s) := by
  have hle1 : ∀ u v : Q, u ≤ Q.one →
      Q.abs (psiRoof v - psiRoof u - dpsiRoof u * (v - u)) ≤ Q.mk' 1 8 * Q.sq (v - u) := by
    intro u v hu1
    have hdu := Q.den_pos_int u; have hdv := Q.den_pos_int v
    have h18_sq : ∀ x : Q, Q.zero ≤ Q.mk' 1 8 * Q.sq x := fun x => Q.mul_nonneg q0_le_18 (Q.sq_nonneg x)
    apply Q.abs_le_of_bounds
    · unfold psiRoof dpsiRoof
      by_cases hu0 : u ≤ Q.zero
      · simp only [hu0, ↓reduceIte]
        have hu0i : u.num ≤ 0 := by change u.num * 1 ≤ 0 * (u.den : Int) at hu0; omega
        have hrem_eq : ∀ y : Q, Q.eqv (y - Q.zero - Q.zero * (v - u)) y := fun y => by
          unfold Q.eqv Q.zero
          change ((y.num * 1 + (-0) * (y.den : Int)) * ((1 * (v.den * u.den) : Nat) : Int)
                  + (-(0 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))) * ((y.den * 1 : Nat) : Int))
                 * (y.den : Int)
               = y.num * (((y.den * 1) * (1 * (v.den * u.den)) : Nat) : Int)
          simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul]; grind
        apply Q.le_of_eqv_left (hrem_eq _)
        by_cases hv0 : v ≤ Q.zero
        · simp only [hv0, ↓reduceIte]; exact h18_sq _
        · simp only [hv0, ↓reduceIte]
          have hv0i : 0 < v.num := by change ¬ (v.num * 1 ≤ 0 * (v.den : Int)) at hv0; omega
          have hv_le_vu : Q.sq v ≤ Q.sq (v - u) := by
            unfold Q.sq
            change (v.num * v.num) * (((v.den * u.den) * (v.den * u.den) : Nat) : Int)
                 ≤ ((v.num * (u.den : Int) + (-u.num) * (v.den : Int))
                    * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))) * ((v.den * v.den : Nat) : Int)
            simp only [Int.natCast_mul]
            have h1 : 0 ≤ (-u.num) * (v.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt hdv)
            have h2 : 0 ≤ v.num * (u.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt hdu)
            have h3 : (v.num * (u.den : Int)) * (v.num * (u.den : Int))
                    ≤ (v.num * (u.den : Int) + (-u.num) * (v.den : Int))
                      * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)) := by
              have hp : 0 ≤ (2 * (v.num * (u.den : Int)) + (-u.num) * (v.den : Int)) * ((-u.num) * (v.den : Int)) :=
                Int.mul_nonneg (by omega) h1
              grind
            have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt (Int.mul_pos hdv hdv))
            grind
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            exact Q.mul_le_mul_of_nonneg_left q0_le_18 hv_le_vu
          · simp only [hv1, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              have hmid : Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - v) ≤ Q.mk' 1 8 * Q.sq v := by
                unfold Q.sq Q.ofNat Q.mk'
                change (1 * ((8 * ((1 * v.den) * (1 * v.den)) : Nat) : Int)
                        + (-(1 * ((2 * (v.den : Int) + (-v.num) * 1) * (2 * (v.den : Int) + (-v.num) * 1)))) * 4)
                       * ((8 * (v.den * v.den) : Nat) : Int)
                     ≤ (1 * (v.num * v.num)) * ((4 * (8 * ((1 * v.den) * (1 * v.den))) : Nat) : Int)
                simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
                  show ((8 : Nat) : Int) = 8 from rfl]
                have hsq : 0 ≤ (v.num - (v.den : Int)) * (v.num - (v.den : Int)) := by
                  rcases Int.le_total 0 (v.num - (v.den : Int)) with h | h
                  · exact Int.mul_nonneg h h
                  · have := Int.mul_nonneg (show 0 ≤ -(v.num - (v.den : Int)) by omega) (show 0 ≤ -(v.num - (v.den : Int)) by omega)
                    rw [Int.neg_mul_neg] at this; exact this
                have hp := Int.mul_nonneg hsq (Int.le_of_lt (Int.mul_pos hdv hdv))
                grind
              exact Q.le_trans hmid (Q.mul_le_mul_of_nonneg_left q0_le_18 hv_le_vu)
            · simp only [hv2, ↓reduceIte]
              have hv2i : 2 * (v.den : Int) < v.num := by change ¬ (v.num * 1 ≤ 2 * (v.den : Int)) at hv2; omega
              have htop : Q.mk' 1 4 ≤ Q.mk' 1 8 * Q.sq v := by
                unfold Q.sq Q.mk'
                change 1 * ((8 * (v.den * v.den) : Nat) : Int) ≤ (1 * (v.num * v.num)) * 4
                simp only [Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]
                have hf : 0 ≤ (v.den : Int) * (v.den : Int) := Int.le_of_lt (Int.mul_pos hdv hdv)
                have h1 : 4 * ((v.den : Int) * (v.den : Int)) ≤ v.num * v.num := by
                  have := Int.mul_le_mul (show 2 * (v.den : Int) ≤ v.num by omega) (show 2 * (v.den : Int) ≤ v.num by omega)
                    (by omega) (by omega)
                  grind
                omega
              exact Q.le_trans htop (Q.mul_le_mul_of_nonneg_left q0_le_18 hv_le_vu)
      · simp only [hu0, hu1, ↓reduceIte]
        have hu0i : 0 < u.num := by change ¬ (u.num * 1 ≤ 0 * (u.den : Int)) at hu0; omega
        have hu1i : u.num ≤ (u.den : Int) := by change u.num * 1 ≤ 1 * (u.den : Int) at hu1; omega
        by_cases hv0 : v ≤ Q.zero
        · simp only [hv0, ↓reduceIte]
          -- (1/8)(v-u)^2 - (0 - (1/8)u^2 - (1/4)u(v-u)) == (1/8) v^2 >= 0!
          have hdiff : Q.eqv
              (Q.mk' 1 8 * Q.sq (v - u) - (Q.zero - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u)))
              (Q.mk' 1 8 * Q.sq v) := by
            unfold Q.eqv Q.zero Q.sq Q.mk'
            change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                    * (((1 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                    + (-((0 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 1)
                         * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                         + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                           * ((1 * (8 * (u.den * u.den)) : Nat) : Int)))
                      * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                   * ((8 * (v.den * v.den) : Nat) : Int)
                 = (1 * (v.num * v.num))
                   * (((8 * ((v.den * u.den) * (v.den * u.den))) * ((1 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
              show ((8 : Nat) : Int) = 8 from rfl]; grind
          exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff) (h18_sq v))
        · simp only [hv0, ↓reduceIte]
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            apply Q.le_of_eqv; unfold Q.eqv Q.sq Q.mk'
            change (((1 * (v.num * v.num)) * ((8 * (u.den * u.den) : Nat) : Int)
                     + (-(1 * (u.num * u.num))) * ((8 * (v.den * v.den) : Nat) : Int))
                    * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                    + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                      * (((8 * (v.den * v.den)) * (8 * (u.den * u.den)) : Nat) : Int))
                   * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int)
                 = (1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int))
                         * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                   * ((((8 * (v.den * v.den)) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
            simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
              show ((8 : Nat) : Int) = 8 from rfl]; grind
          · simp only [hv1, ↓reduceIte]
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              -- (1/8)(v-u)^2 - rem == (1/4)(v - 1)^2 >= 0!
              have hdiff : Q.eqv
                  (Q.mk' 1 8 * Q.sq (v - u)
                   - ((Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - v)) - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u)))
                  (Q.mk' 1 4 * Q.sq (v - Q.one)) := by
                unfold Q.eqv Q.one Q.ofNat Q.sq Q.mk'
                change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                        * ((((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                        + (-(((1 * ((8 * ((1 * v.den) * (1 * v.den)) : Nat) : Int)
                               + (-(1 * ((2 * (v.den : Int) + (-v.num) * 1) * (2 * (v.den : Int) + (-v.num) * 1)))) * 4)
                              * ((8 * (u.den * u.den) : Nat) : Int)
                              + (-(1 * (u.num * u.num))) * ((4 * (8 * ((1 * v.den) * (1 * v.den))) : Nat) : Int))
                             * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                             + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                               * (((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den)) : Nat) : Int)))
                          * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                       * ((4 * ((v.den * 1) * (v.den * 1)) : Nat) : Int)
                     = (1 * ((v.num * 1 + (-1) * (v.den : Int)) * (v.num * 1 + (-1) * (v.den : Int))))
                       * (((8 * ((v.den * u.den) * (v.den * u.den)))
                           * (((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
                simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
                  show ((8 : Nat) : Int) = 8 from rfl]; grind
              exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff)
                (Q.mul_nonneg q0_le_14 (Q.sq_nonneg _)))
            · simp only [hv2, ↓reduceIte]
              have hv2_ge : Q.zero ≤ v - Q.ofNat 2 := Q.sub_nonneg_iff.mpr (Q.le_of_lt (by
                change ¬ (v.num * 1 ≤ 2 * (v.den : Int)) at hv2
                change 2 * (v.den : Int) < v.num * 1; omega))
              have hv2_pos : Q.zero ≤ v + Q.ofNat 2 := by
                change ¬ (v.num * 1 ≤ 2 * (v.den : Int)) at hv2
                change 0 * ((v.den * 1 : Nat) : Int) ≤ (v.num * 1 + 2 * (v.den : Int)) * 1; omega
              -- (1/8)(v-u)^2 - rem == (1/8)(v-2)(v+2) + 1/4 >= 0!
              have hdiff : Q.eqv
                  (Q.mk' 1 8 * Q.sq (v - u) - (Q.mk' 1 4 - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u)))
                  (Q.mk' 1 8 * (v - Q.ofNat 2) * (v + Q.ofNat 2) + Q.mk' 1 4) := by
                unfold Q.eqv Q.ofNat Q.sq Q.mk'
                change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                        * (((4 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                        + (-((1 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 4)
                             * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                             + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                               * ((4 * (8 * (u.den * u.den)) : Nat) : Int)))
                          * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                       * ((((8 * (v.den * 1)) * (v.den * 1)) * 4 : Nat) : Int)
                     = ((1 * (v.num * 1 + (-2) * (v.den : Int)) * (v.num * 1 + 2 * (v.den : Int))) * 4
                        + 1 * (((8 * (v.den * 1)) * (v.den * 1) : Nat) : Int))
                       * (((8 * ((v.den * u.den) * (v.den * u.den))) * ((4 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
                simp only [Nat.mul_one, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
                  show ((8 : Nat) : Int) = 8 from rfl]; grind
              have hrhs_nn : Q.zero ≤ Q.mk' 1 8 * (v - Q.ofNat 2) * (v + Q.ofNat 2) + Q.mk' 1 4 :=
                Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
                  (Q.add_le_add (Q.mul_nonneg (Q.mul_nonneg q0_le_18 hv2_ge) hv2_pos) q0_le_14)
              exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff) hrhs_nn)
    · -- Lower bound: -(psiRoof v - psiRoof u - dpsiRoof u * (v - u)) <= (1/8) * (v - u)^2
      unfold psiRoof dpsiRoof
      by_cases hu0 : u ≤ Q.zero
      · simp only [hu0, ↓reduceIte]
        have hrem_eq : ∀ y : Q, Q.eqv (-(y - Q.zero - Q.zero * (v - u))) (-y) := fun y => by
          unfold Q.eqv Q.zero
          change (-((y.num * 1 + (-0) * (y.den : Int)) * ((1 * (v.den * u.den) : Nat) : Int)
                    + (-(0 * (v.num * (u.den : Int) + (-u.num) * (v.den : Int)))) * ((y.den * 1 : Nat) : Int)))
                 * (y.den : Int)
               = (-y.num) * (((y.den * 1) * (1 * (v.den * u.den)) : Nat) : Int)
          simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul]; grind
        apply Q.le_of_eqv_left (hrem_eq _)
        have hy_nn : Q.zero ≤ (if v ≤ Q.zero then Q.zero else if v ≤ Q.one then Q.mk' 1 8 * Q.sq v
            else if v ≤ Q.ofNat 2 then Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - v) else Q.mk' 1 4) := by
          split
          · exact Q.le_refl _
          · split
            · exact h18_sq _
            · rename_i hv1
              split
              · rename_i hv2
                -- 1/4 - (1/8)(2-v)^2 >= 0 since 1 < v <= 2 => 0 <= 2-v < 1 => (2-v)^2 < 1 <= 2
                have hv1i : (v.den : Int) < v.num := by change ¬ (v.num * 1 ≤ 1 * (v.den : Int)) at hv1; omega
                have hv2i : v.num ≤ 2 * (v.den : Int) := by change v.num * 1 ≤ 2 * (v.den : Int) at hv2; omega
                unfold Q.zero Q.ofNat Q.sq Q.mk'
                change 0 * ((4 * (8 * ((1 * v.den) * (1 * v.den))) : Nat) : Int)
                     ≤ (1 * ((8 * ((1 * v.den) * (1 * v.den)) : Nat) : Int)
                        + (-(1 * ((2 * (v.den : Int) + (-v.num) * 1) * (2 * (v.den : Int) + (-v.num) * 1)))) * 4) * 1
                simp only [Nat.one_mul, Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]
                have h2v : (2 * (v.den : Int) - v.num) * (2 * (v.den : Int) - v.num) ≤ (v.den : Int) * (v.den : Int) :=
                  Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
                grind
              · exact q0_le_14
        have hneg_le0 : -(if v ≤ Q.zero then Q.zero else if v ≤ Q.one then Q.mk' 1 8 * Q.sq v
            else if v ≤ Q.ofNat 2 then Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - v) else Q.mk' 1 4) ≤ Q.zero := by
          exact Q.le_of_eqv_right (by decide : Q.eqv (-Q.zero) Q.zero) (Q.neg_le_neg hy_nn)
        exact Q.le_trans hneg_le0 (h18_sq _)
      · simp only [hu0, hu1, ↓reduceIte]
        have hu0q : Q.zero ≤ u := Q.le_of_lt (by
          change ¬ (u.num * 1 ≤ 0 * (u.den : Int)) at hu0; change 0 * (u.den : Int) < u.num * 1; omega)
        have h1mu : Q.zero ≤ Q.one - u := Q.sub_nonneg_iff.mpr hu1
        by_cases hv0 : v ≤ Q.zero
        · simp only [hv0, ↓reduceIte]
          have hmv : Q.zero ≤ -v := Q.le_of_eqv_left (by decide : Q.eqv Q.zero (-Q.zero)) (Q.neg_le_neg hv0)
          -- (1/8)(v-u)^2 - (-(0 - (1/8)u^2 - (1/4)u(v-u))) == (1/8)v^2 + (1/2)u(-v) + (1/4)u^2 >= 0!
          have hdiff : Q.eqv
              (Q.mk' 1 8 * Q.sq (v - u) - (-(Q.zero - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u))))
              (Q.mk' 1 8 * Q.sq v + Q.mk' 1 2 * u * (-v) + Q.mk' 1 4 * Q.sq u) := by
            unfold Q.eqv Q.zero Q.sq Q.mk'
            change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                    * (((1 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                    + (-(-((0 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 1)
                           * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                           + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                             * ((1 * (8 * (u.den * u.den)) : Nat) : Int))))
                      * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                   * ((((8 * (v.den * v.den)) * ((2 * u.den) * v.den)) * (4 * (u.den * u.den)) : Nat) : Int)
                 = (((1 * (v.num * v.num)) * (((2 * u.den) * v.den : Nat) : Int)
                     + (1 * u.num * (-v.num)) * ((8 * (v.den * v.den) : Nat) : Int))
                    * ((4 * (u.den * u.den) : Nat) : Int)
                    + (1 * (u.num * u.num)) * (((8 * (v.den * v.den)) * ((2 * u.den) * v.den) : Nat) : Int))
                   * (((8 * ((v.den * u.den) * (v.den * u.den))) * ((1 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
              show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl]; grind
          have hrhs_nn : Q.zero ≤ Q.mk' 1 8 * Q.sq v + Q.mk' 1 2 * u * (-v) + Q.mk' 1 4 * Q.sq u := by
            have h12 : Q.zero ≤ Q.mk' 1 8 * Q.sq v + Q.mk' 1 2 * u * (-v) :=
              Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
                (Q.add_le_add (h18_sq v) (Q.mul_nonneg (Q.mul_nonneg q0_le_12 hu0q) hmv))
            exact Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
              (Q.add_le_add h12 (Q.mul_nonneg q0_le_14 (Q.sq_nonneg u)))
          exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff) hrhs_nn)
        · simp only [hv0, ↓reduceIte]
          by_cases hv1 : v ≤ Q.one
          · simp only [hv1, ↓reduceIte]
            -- rem == +(1/8)(v-u)^2 >= 0 => -rem <= +(1/8)(v-u)^2!
            have heq : Q.eqv (Q.mk' 1 8 * Q.sq v - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u)) (Q.mk' 1 8 * Q.sq (v - u)) := by
              unfold Q.eqv Q.sq Q.mk'
              change (((1 * (v.num * v.num)) * ((8 * (u.den * u.den) : Nat) : Int)
                       + (-(1 * (u.num * u.num))) * ((8 * (v.den * v.den) : Nat) : Int))
                      * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                      + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                        * (((8 * (v.den * v.den)) * (8 * (u.den * u.den)) : Nat) : Int))
                     * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int)
                   = (1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int))
                           * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                     * ((((8 * (v.den * v.den)) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
              simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
                show ((8 : Nat) : Int) = 8 from rfl]; grind
            have hneg_eq : Q.eqv (-(Q.mk' 1 8 * Q.sq v - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u))) (-(Q.mk' 1 8 * Q.sq (v - u))) := by
              let A := Q.mk' 1 8 * Q.sq v - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u)
              let B := Q.mk' 1 8 * Q.sq (v - u)
              unfold Q.eqv at heq ⊢; change (-A.num) * (B.den : Int) = (-B.num) * (A.den : Int); grind
            exact Q.le_of_eqv_left hneg_eq (Q.le_trans (Q.le_of_eqv_right (by decide : Q.eqv (-Q.zero) Q.zero) (Q.neg_le_neg (h18_sq _))) (h18_sq _))
          · simp only [hv1, ↓reduceIte]
            have hvm1 : Q.zero ≤ v - Q.one := Q.sub_nonneg_iff.mpr (Q.le_of_lt (by
              change ¬ (v.num * 1 ≤ 1 * (v.den : Int)) at hv1; change 1 * (v.den : Int) < v.num * 1; omega))
            by_cases hv2 : v ≤ Q.ofNat 2
            · simp only [hv2, ↓reduceIte]
              -- (1/8)(v-u)^2 - (-rem) == (1/4)(1-u)^2 + (1/2)(1-u)(v-1) >= 0!
              have hdiff : Q.eqv
                  (Q.mk' 1 8 * Q.sq (v - u)
                   - (-((Q.mk' 1 4 - Q.mk' 1 8 * Q.sq (Q.ofNat 2 - v)) - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u))))
                  (Q.mk' 1 4 * Q.sq (Q.one - u) + Q.mk' 1 2 * (Q.one - u) * (v - Q.one)) := by
                unfold Q.eqv Q.one Q.ofNat Q.sq Q.mk'
                change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                        * ((((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                        + (-(-(((1 * ((8 * ((1 * v.den) * (1 * v.den)) : Nat) : Int)
                                + (-(1 * ((2 * (v.den : Int) + (-v.num) * 1) * (2 * (v.den : Int) + (-v.num) * 1)))) * 4)
                               * ((8 * (u.den * u.den) : Nat) : Int)
                               + (-(1 * (u.num * u.num))) * ((4 * (8 * ((1 * v.den) * (1 * v.den))) : Nat) : Int))
                              * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                              + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                                * (((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den)) : Nat) : Int))))
                          * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                       * (((4 * ((1 * u.den) * (1 * u.den))) * ((2 * (1 * u.den)) * (v.den * 1)) : Nat) : Int)
                     = ((1 * ((1 * (u.den : Int) + (-u.num) * 1) * (1 * (u.den : Int) + (-u.num) * 1)))
                        * (((2 * (1 * u.den)) * (v.den * 1) : Nat) : Int)
                        + (1 * (1 * (u.den : Int) + (-u.num) * 1) * (v.num * 1 + (-1) * (v.den : Int)))
                        * ((4 * ((1 * u.den) * (1 * u.den)) : Nat) : Int))
                       * (((8 * ((v.den * u.den) * (v.den * u.den)))
                           * (((4 * (8 * ((1 * v.den) * (1 * v.den)))) * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
                simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
                  show ((4 : Nat) : Int) = 4 from rfl, show ((8 : Nat) : Int) = 8 from rfl]; grind
              have hrhs_nn : Q.zero ≤ Q.mk' 1 4 * Q.sq (Q.one - u) + Q.mk' 1 2 * (Q.one - u) * (v - Q.one) :=
                Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
                  (Q.add_le_add (Q.mul_nonneg q0_le_14 (Q.sq_nonneg _))
                                (Q.mul_nonneg (Q.mul_nonneg q0_le_12 h1mu) hvm1))
              exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff) hrhs_nn)
            · simp only [hv2, ↓reduceIte]
              -- (1/8)(v-u)^2 - (-rem) == (1/8)(v - 2u)^2 + (1/4)(1 - u)(1 + u) >= 0!
              have h1pu : Q.zero ≤ Q.one + u :=
                Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
                  (Q.add_le_add (show Q.zero ≤ Q.one by decide) hu0q)
              have hdiff : Q.eqv
                  (Q.mk' 1 8 * Q.sq (v - u) - (-(Q.mk' 1 4 - Q.mk' 1 8 * Q.sq u - Q.mk' 1 4 * u * (v - u))))
                  (Q.mk' 1 8 * Q.sq (v - Q.ofNat 2 * u) + Q.mk' 1 4 * (Q.one - u) * (Q.one + u)) := by
                unfold Q.eqv Q.one Q.ofNat Q.sq Q.mk'
                change ((1 * ((v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                        * (((4 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den)) : Nat) : Int)
                        + (-(-((1 * ((8 * (u.den * u.den) : Nat) : Int) + (-(1 * (u.num * u.num))) * 4)
                               * (((4 * u.den) * (v.den * u.den) : Nat) : Int)
                               + (-((1 * u.num) * (v.num * (u.den : Int) + (-u.num) * (v.den : Int))))
                                 * ((4 * (8 * (u.den * u.den)) : Nat) : Int))))
                          * ((8 * ((v.den * u.den) * (v.den * u.den)) : Nat) : Int))
                       * (((8 * ((v.den * (1 * u.den)) * (v.den * (1 * u.den)))) * ((4 * (1 * u.den)) * (1 * u.den)) : Nat) : Int)
                     = ((1 * ((v.num * ((1 * u.den : Nat) : Int) + (-(2 * u.num)) * (v.den : Int))
                              * (v.num * ((1 * u.den : Nat) : Int) + (-(2 * u.num)) * (v.den : Int))))
                        * (((4 * (1 * u.den)) * (1 * u.den) : Nat) : Int)
                        + (1 * (1 * (u.den : Int) + (-u.num) * 1) * (1 * (u.den : Int) + u.num * 1))
                        * ((8 * ((v.den * (1 * u.den)) * (v.den * (1 * u.den))) : Nat) : Int))
                       * (((8 * ((v.den * u.den) * (v.den * u.den))) * ((4 * (8 * (u.den * u.den))) * ((4 * u.den) * (v.den * u.den))) : Nat) : Int)
                simp only [Nat.one_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl,
                  show ((8 : Nat) : Int) = 8 from rfl]; grind
              have hrhs_nn : Q.zero ≤ Q.mk' 1 8 * Q.sq (v - Q.ofNat 2 * u) + Q.mk' 1 4 * (Q.one - u) * (Q.one + u) :=
                Q.le_of_eqv_left (by decide : Q.eqv Q.zero (Q.zero + Q.zero))
                  (Q.add_le_add (h18_sq _) (Q.mul_nonneg (Q.mul_nonneg q0_le_14 h1mu) h1pu))
              exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_right (Q.eqv_symm hdiff) hrhs_nn)
  by_cases hs1 : s ≤ Q.one
  · exact hle1 s t hs1
  · -- Use reflection symmetry s' = 2 - s <= 1, t' = 2 - t!
    have hs' : Q.ofNat 2 - s ≤ Q.one := by
      change ¬ (s.num * 1 ≤ 1 * (s.den : Int)) at hs1
      change (2 * (s.den : Int) + (-s.num) * 1) * 1 ≤ 1 * ((1 * s.den : Nat) : Int); omega
    have hsym := hle1 (Q.ofNat 2 - s) (Q.ofNat 2 - t) hs'
    have hps := psiRoof_symm s
    have hpt := psiRoof_symm t
    have hrem_sym : Q.eqv
        (psiRoof (Q.ofNat 2 - t) - psiRoof (Q.ofNat 2 - s) - dpsiRoof (Q.ofNat 2 - s) * ((Q.ofNat 2 - t) - (Q.ofNat 2 - s)))
        (-(psiRoof t - psiRoof s - dpsiRoof s * (t - s))) := by
      let pt' := psiRoof (Q.ofNat 2 - t); let ps' := psiRoof (Q.ofNat 2 - s)
      let dps' := dpsiRoof (Q.ofNat 2 - s)
      let pt := psiRoof t; let ps := psiRoof s; let dps := dpsiRoof s
      have h1 : Q.eqv (pt' - ps') (ps - pt) := by
        have h1a : Q.eqv (pt' - ps') ((Q.mk' 1 4 - pt) - (Q.mk' 1 4 - ps)) := by
          let a := Q.mk' 1 4 - pt; let b := Q.mk' 1 4 - ps
          have ea := hpt.1; have eb := hps.1
          unfold Q.eqv at ea eb ⊢
          change (pt'.num * (ps'.den : Int) + (-ps'.num) * (pt'.den : Int)) * ((a.den * b.den : Nat) : Int)
               = (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((pt'.den * ps'.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        have h1b : Q.eqv ((Q.mk' 1 4 - pt) - (Q.mk' 1 4 - ps)) (ps - pt) := by
          unfold Q.eqv Q.mk'
          change ((1 * (pt.den : Int) + (-pt.num) * 4) * ((4 * ps.den : Nat) : Int)
                  + (-(1 * (ps.den : Int) + (-ps.num) * 4)) * ((4 * pt.den : Nat) : Int))
                 * ((ps.den * pt.den : Nat) : Int)
               = (ps.num * (pt.den : Int) + (-pt.num) * (ps.den : Int))
                 * (((4 * pt.den) * (4 * ps.den) : Nat) : Int)
          simp only [Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]; grind
        exact Q.eqv_trans h1a h1b
      have h2 : Q.eqv (dps' * ((Q.ofNat 2 - t) - (Q.ofNat 2 - s))) (-(dps * (t - s))) := by
        have hd_eq : Q.eqv ((Q.ofNat 2 - t) - (Q.ofNat 2 - s)) (s - t) := by
          unfold Q.eqv Q.ofNat
          change ((2 * (t.den : Int) + (-t.num) * 1) * ((1 * s.den : Nat) : Int)
                  + (-(2 * (s.den : Int) + (-s.num) * 1)) * ((1 * t.den : Nat) : Int))
                 * ((s.den * t.den : Nat) : Int)
               = (s.num * (t.den : Int) + (-t.num) * (s.den : Int))
                 * (((1 * t.den) * (1 * s.den) : Nat) : Int)
          simp only [Nat.one_mul, Int.natCast_mul]; grind
        let d' := (Q.ofNat 2 - t) - (Q.ofNat 2 - s)
        have hdp := hps.2
        unfold Q.eqv at hdp hd_eq ⊢
        change (dps'.num * d'.num) * ((dps.den * (t.den * s.den) : Nat) : Int)
             = (-(dps.num * (t.num * (s.den : Int) + (-s.num) * (t.den : Int)))) * ((dps'.den * d'.den : Nat) : Int)
        change d'.num * ((s.den * t.den : Nat) : Int) = (s.num * (t.den : Int) + (-t.num) * (s.den : Int)) * (d'.den : Int) at hd_eq
        simp only [Int.natCast_mul] at hd_eq ⊢; grind
      let X := pt' - ps'; let Y := dps' * ((Q.ofNat 2 - t) - (Q.ofNat 2 - s))
      let Z := dps * (t - s)
      unfold Q.eqv at h1 h2 ⊢
      change (X.num * (Y.den : Int) + (-Y.num) * (X.den : Int)) * (((pt.den * ps.den) * Z.den : Nat) : Int)
           = (-((pt.num * (ps.den : Int) + (-ps.num) * (pt.den : Int)) * (Z.den : Int)
                + (-Z.num) * ((pt.den * ps.den : Nat) : Int)))
             * ((X.den * Y.den : Nat) : Int)
      change X.num * ((ps.den * pt.den : Nat) : Int) = (ps.num * (pt.den : Int) + (-pt.num) * (ps.den : Int)) * (X.den : Int) at h1
      change Y.num * (Z.den : Int) = (-Z.num) * (Y.den : Int) at h2
      simp only [Int.natCast_mul] at h1 h2 ⊢; grind
    have habs_neg : ∀ x : Q, Q.eqv (Q.abs (-x)) (Q.abs x) := fun x => by
      unfold Q.eqv Q.abs; change ((-x.num).natAbs : Int) * (x.den : Int) = (x.num.natAbs : Int) * (x.den : Int)
      rw [Int.natAbs_neg]
    have hlhs : Q.eqv (Q.abs (psiRoof t - psiRoof s - dpsiRoof s * (t - s)))
                      (Q.abs (psiRoof (Q.ofNat 2 - t) - psiRoof (Q.ofNat 2 - s) - dpsiRoof (Q.ofNat 2 - s) * ((Q.ofNat 2 - t) - (Q.ofNat 2 - s)))) :=
      Q.eqv_trans (Q.eqv_symm (habs_neg _)) (Q.abs_eqv_congr (Q.eqv_symm hrem_sym))
    have hrhs : Q.eqv (Q.mk' 1 8 * Q.sq ((Q.ofNat 2 - t) - (Q.ofNat 2 - s))) (Q.mk' 1 8 * Q.sq (t - s)) := by
      unfold Q.eqv Q.sq Q.ofNat Q.mk'
      change (1 * (((2 * (t.den : Int) + (-t.num) * 1) * ((1 * s.den : Nat) : Int)
                    + (-(2 * (s.den : Int) + (-s.num) * 1)) * ((1 * t.den : Nat) : Int))
                   * ((2 * (t.den : Int) + (-t.num) * 1) * ((1 * s.den : Nat) : Int)
                    + (-(2 * (s.den : Int) + (-s.num) * 1)) * ((1 * t.den : Nat) : Int))))
             * ((8 * ((t.den * s.den) * (t.den * s.den)) : Nat) : Int)
           = (1 * ((t.num * (s.den : Int) + (-s.num) * (t.den : Int))
                   * (t.num * (s.den : Int) + (-s.num) * (t.den : Int))))
             * ((8 * (((1 * t.den) * (1 * s.den)) * ((1 * t.den) * (1 * s.den))) : Nat) : Int)
      simp only [Nat.one_mul, Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]; grind
    exact Q.le_of_eqv_left hlhs (Q.le_of_eqv_right hrhs hsym)

/-- THEOREM 4(b') — Universal Quadratic Smoothness Bounds Linking `fWitnessA` and `gradWitnessA`:
    Witness A (`f_A(x,y) = psiRoof(x+y) + (1/4)(x^2 - y^2)`) UNIVERSALLY satisfies
    `IsSmoothQuadBoundsLInf Q.one fWitnessA gradWitnessA` on ALL of Q^2, formally bridging
    the function values `fWitnessA` to its gradient `gradWitnessA` (and directly inhabiting
    the hypothesis of `thm4_banach_midpoint_conjugate_sound`)! -/
theorem thm4_witnessA_satisfies_quad_bounds :
    IsSmoothQuadBoundsLInf Q.one fWitnessA gradWitnessA := by
  have hrem_split : ∀ x z : Vec2,
      Q.eqv (fWitnessA z - (fWitnessA x + Vec2.dot (gradWitnessA x) (Vec2.sub z x)))
            ((psiRoof (z.x + z.y) - psiRoof (x.x + x.y) - dpsiRoof (x.x + x.y) * ((z.x + z.y) - (x.x + x.y)))
             + Q.mk' 1 4 * (Q.sq (z.x - x.x) - Q.sq (z.y - x.y))) := by
    intro x z
    let s := x.x + x.y; let t := z.x + z.y
    let ps := psiRoof s; let pt := psiRoof t; let dp := dpsiRoof s
    let dx := z.x - x.x; let dy := z.y - x.y
    have hts : Q.eqv (t - s) (dx + dy) := by
      unfold t s dx dy Q.eqv
      change ((z.x.num * (z.y.den : Int) + z.y.num * (z.x.den : Int)) * ((x.x.den * x.y.den : Nat) : Int)
              + (-(x.x.num * (x.y.den : Int) + x.y.num * (x.x.den : Int))) * ((z.x.den * z.y.den : Nat) : Int))
             * (((z.x.den * x.x.den) * (z.y.den * x.y.den) : Nat) : Int)
           = ((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)) * ((z.y.den * x.y.den : Nat) : Int)
              + (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int)) * ((z.x.den * x.x.den : Nat) : Int))
             * (((z.x.den * z.y.den) * (x.x.den * x.y.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hq_quad : Q.eqv
        (Q.mk' 1 4 * (Q.sq z.x - Q.sq z.y) - (Q.mk' 1 4 * (Q.sq x.x - Q.sq x.y)
         + (Q.mk' 1 2 * x.x * dx - Q.mk' 1 2 * x.y * dy)))
        (Q.mk' 1 4 * (Q.sq dx - Q.sq dy)) := by
      unfold dx dy Q.eqv Q.sq Q.mk'
      change ((1 * ((z.x.num * z.x.num) * ((z.y.den * z.y.den : Nat) : Int) + (-(z.y.num * z.y.num)) * ((z.x.den * z.x.den : Nat) : Int)))
              * (((4 * ((x.x.den * x.x.den) * (x.y.den * x.y.den)))
                  * (((2 * x.x.den) * (z.x.den * x.x.den)) * ((2 * x.y.den) * (z.y.den * x.y.den))) : Nat) : Int)
              + (-((1 * ((x.x.num * x.x.num) * ((x.y.den * x.y.den : Nat) : Int) + (-(x.y.num * x.y.num)) * ((x.x.den * x.x.den : Nat) : Int)))
                   * ((((2 * x.x.den) * (z.x.den * x.x.den)) * ((2 * x.y.den) * (z.y.den * x.y.den)) : Nat) : Int)
                   + ((1 * x.x.num * (z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)))
                      * (((2 * x.y.den) * (z.y.den * x.y.den) : Nat) : Int)
                      + (-(1 * x.y.num * (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int))))
                      * (((2 * x.x.den) * (z.x.den * x.x.den) : Nat) : Int))
                     * ((4 * ((x.x.den * x.x.den) * (x.y.den * x.y.den)) : Nat) : Int)))
                * ((4 * ((z.x.den * z.x.den) * (z.y.den * z.y.den)) : Nat) : Int))
             * ((4 * (((z.x.den * x.x.den) * (z.x.den * x.x.den)) * ((z.y.den * x.y.den) * (z.y.den * x.y.den))) : Nat) : Int)
           = (1 * (((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int))
                    * (z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)))
                   * (((z.y.den * x.y.den) * (z.y.den * x.y.den) : Nat) : Int)
                   + (-((z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int))
                        * (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int))))
                   * (((z.x.den * x.x.den) * (z.x.den * x.x.den) : Nat) : Int)))
             * (((4 * ((z.x.den * z.x.den) * (z.y.den * z.y.den)))
                 * ((4 * ((x.x.den * x.x.den) * (x.y.den * x.y.den)))
                    * (((2 * x.x.den) * (z.x.den * x.x.den)) * ((2 * x.y.den) * (z.y.den * x.y.den)))) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl]; grind
    have hdot_split : Q.eqv (Vec2.dot (gradWitnessA x) (Vec2.sub z x))
                            (dp * (t - s) + (Q.mk' 1 2 * x.x * dx - Q.mk' 1 2 * x.y * dy)) := by
      have h1 : Q.eqv (Vec2.dot (gradWitnessA x) (Vec2.sub z x))
                      (dp * (dx + dy) + (Q.mk' 1 2 * x.x * dx - Q.mk' 1 2 * x.y * dy)) := by
        unfold Vec2.dot gradWitnessA Vec2.sub Q.eqv
        change (((dp.num * ((2 * x.x.den : Nat) : Int) + (1 * x.x.num) * (dp.den : Int)) * dx.num
                 * (((dp.den * (2 * x.y.den)) * dy.den : Nat) : Int)
                 + (dp.num * ((2 * x.y.den : Nat) : Int) + (-(1 * x.y.num)) * (dp.den : Int)) * dy.num
                 * (((dp.den * (2 * x.x.den)) * dx.den : Nat) : Int))
                * (((dp.den * (dx.den * dy.den)) * (((2 * x.x.den) * dx.den) * ((2 * x.y.den) * dy.den)) : Nat) : Int))
             = ((dp.num * (dx.num * (dy.den : Int) + dy.num * (dx.den : Int))
                 * ((((2 * x.x.den) * dx.den) * ((2 * x.y.den) * dy.den) : Nat) : Int)
                 + ((1 * x.x.num * dx.num) * (((2 * x.y.den) * dy.den : Nat) : Int)
                    + (-(1 * x.y.num * dy.num)) * (((2 * x.x.den) * dx.den : Nat) : Int))
                   * ((dp.den * (dx.den * dy.den) : Nat) : Int))
                * ((((dp.den * (2 * x.x.den)) * dx.den) * ((dp.den * (2 * x.y.den)) * dy.den) : Nat) : Int))
        simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
      have h2 : Q.eqv (dp * (dx + dy)) (dp * (t - s)) := by
        let a := dx + dy; let b := t - s
        unfold Q.eqv at hts ⊢
        change (dp.num * a.num) * ((dp.den * b.den : Nat) : Int) = (dp.num * b.num) * ((dp.den * a.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact Q.eqv_trans h1 (Q.add_eqv_congr h2 (Q.eqv_refl _))
    let qz := Q.mk' 1 4 * (Q.sq z.x - Q.sq z.y)
    let qx := Q.mk' 1 4 * (Q.sq x.x - Q.sq x.y)
    let qd := Q.mk' 1 2 * x.x * dx - Q.mk' 1 2 * x.y * dy
    let qrem := Q.mk' 1 4 * (Q.sq dx - Q.sq dy)
    let dts := dp * (t - s)
    let D := Vec2.dot (gradWitnessA x) (Vec2.sub z x)
    have hL : Q.eqv ((pt + qz) - ((ps + qx) + D)) ((pt + qz) - ((ps + qx) + (dts + qd))) := by
      let A := pt + qz; let B := ps + qx; let E := dts + qd
      unfold Q.eqv at hdot_split ⊢
      change (A.num * ((B.den * D.den : Nat) : Int) + (-(B.num * (D.den : Int) + D.num * (B.den : Int))) * (A.den : Int))
             * ((A.den * (B.den * E.den) : Nat) : Int)
           = (A.num * ((B.den * E.den : Nat) : Int) + (-(B.num * (E.den : Int) + E.num * (B.den : Int))) * (A.den : Int))
             * ((A.den * (B.den * D.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hM : Q.eqv ((pt + qz) - ((ps + qx) + (dts + qd))) ((pt - ps - dts) + (qz - (qx + qd))) := by
      unfold Q.eqv
      change ((pt.num * (qz.den : Int) + qz.num * (pt.den : Int)) * (((ps.den * qx.den) * (dts.den * qd.den) : Nat) : Int)
              + (-((ps.num * (qx.den : Int) + qx.num * (ps.den : Int)) * ((dts.den * qd.den : Nat) : Int)
                   + (dts.num * (qd.den : Int) + qd.num * (dts.den : Int)) * ((ps.den * qx.den : Nat) : Int)))
                * ((pt.den * qz.den : Nat) : Int))
             * ((((pt.den * ps.den) * dts.den) * (qz.den * (qx.den * qd.den)) : Nat) : Int)
           = (((pt.num * (ps.den : Int) + (-ps.num) * (pt.den : Int)) * (dts.den : Int)
               + (-dts.num) * ((pt.den * ps.den : Nat) : Int))
              * ((qz.den * (qx.den * qd.den) : Nat) : Int)
              + (qz.num * ((qx.den * qd.den : Nat) : Int)
                 + (-(qx.num * (qd.den : Int) + qd.num * (qx.den : Int))) * (qz.den : Int))
                * (((pt.den * ps.den) * dts.den : Nat) : Int))
             * (((pt.den * qz.den) * ((ps.den * qx.den) * (dts.den * qd.den)) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact Q.eqv_trans hL (Q.eqv_trans hM (Q.add_eqv_congr (Q.eqv_refl _) hq_quad))
  have hhalf_one : ∀ a : Q, Q.eqv (Q.mk' 1 2 * Q.one * a) (Q.mk' 1 2 * a) := by
    intro a; unfold Q.eqv Q.one
    change (1 * 1 * a.num) * ((2 * a.den : Nat) : Int) = (1 * a.num) * (((2 * 1) * a.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hsq_le : ∀ a b : Q, Q.abs a ≤ b → Q.sq a ≤ Q.sq b := by
    intro a b h
    have hb : Q.zero ≤ b := Q.le_trans (Q.abs_nonneg a) h
    have ha : Q.eqv (Q.sq (Q.abs a)) (Q.sq a) := by
      unfold Q.eqv Q.sq Q.abs
      change ((a.num.natAbs : Int) * (a.num.natAbs : Int)) * ((a.den * a.den : Nat) : Int)
           = (a.num * a.num) * ((a.den * a.den : Nat) : Int)
      have hn : (a.num.natAbs : Int) * (a.num.natAbs : Int) = a.num * a.num := by
        rcases Int.le_total 0 a.num with h1 | h1
        · have e : (a.num.natAbs : Int) = a.num := by omega
          rw [e]
        · have e : (a.num.natAbs : Int) = -a.num := by omega
          rw [e, Int.neg_mul_neg]
      rw [hn]
    exact Q.le_of_eqv_left (Q.eqv_symm ha)
      (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg a) h) (Q.mul_le_mul_of_nonneg_right h hb))
  constructor
  · intro x z
    let dx := z.x - x.x; let dy := z.y - x.y; let M := Vec2.linf (Vec2.sub z x)
    have hpsi := Q.le_trans (Q.le_abs_self _) (psiRoof_quad_bounds (x.x + x.y) (z.x + z.y))
    have hsq_ts : Q.eqv (Q.mk' 1 8 * Q.sq ((z.x + z.y) - (x.x + x.y))) (Q.mk' 1 8 * Q.sq (dx + dy)) := by
      unfold dx dy Q.eqv Q.sq Q.mk'
      change (1 * (((z.x.num * (z.y.den : Int) + z.y.num * (z.x.den : Int)) * ((x.x.den * x.y.den : Nat) : Int)
                    + (-(x.x.num * (x.y.den : Int) + x.y.num * (x.x.den : Int))) * ((z.x.den * z.y.den : Nat) : Int))
                   * ((z.x.num * (z.y.den : Int) + z.y.num * (z.x.den : Int)) * ((x.x.den * x.y.den : Nat) : Int)
                    + (-(x.x.num * (x.y.den : Int) + x.y.num * (x.x.den : Int))) * ((z.x.den * z.y.den : Nat) : Int))))
             * ((8 * (((z.x.den * x.x.den) * (z.y.den * x.y.den)) * ((z.x.den * x.x.den) * (z.y.den * x.y.den))) : Nat) : Int)
           = (1 * (((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)) * ((z.y.den * x.y.den : Nat) : Int)
                    + (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int)) * ((z.x.den * x.x.den : Nat) : Int))
                   * ((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)) * ((z.y.den * x.y.den : Nat) : Int)
                    + (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int)) * ((z.x.den * x.x.den : Nat) : Int))))
             * ((8 * (((z.x.den * z.y.den) * (x.x.den * x.y.den)) * ((z.x.den * z.y.den) * (x.x.den * x.y.den))) : Nat) : Int)
      simp only [Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]; grind
    have hpsi' := Q.le_of_eqv_right hsq_ts hpsi
    -- Key 1-line identity: (1/8)(dx+dy)^2 + (1/4)(dx^2 - dy^2) <= (1/2) dx^2 <= (1/2) M^2!
    have halg : Q.mk' 1 8 * Q.sq (dx + dy) + Q.mk' 1 4 * (Q.sq dx - Q.sq dy) ≤ Q.mk' 1 2 * Q.sq dx := by
      unfold Q.sq Q.mk'
      change ((1 * ((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * (dx.num * (dy.den : Int) + dy.num * (dx.den : Int))))
              * ((4 * ((dx.den * dx.den) * (dy.den * dy.den)) : Nat) : Int)
              + (1 * ((dx.num * dx.num) * ((dy.den * dy.den : Nat) : Int) + (-(dy.num * dy.num)) * ((dx.den * dx.den : Nat) : Int)))
              * ((8 * ((dx.den * dy.den) * (dx.den * dy.den)) : Nat) : Int))
             * ((2 * (dx.den * dx.den) : Nat) : Int)
           ≤ (1 * (dx.num * dx.num))
             * (((8 * ((dx.den * dy.den) * (dx.den * dy.den))) * (4 * ((dx.den * dx.den) * (dy.den * dy.den))) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl,
        show ((8 : Nat) : Int) = 8 from rfl]
      have hsq : 0 ≤ (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) * (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) := by
        rcases Int.le_total 0 (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) with h | h
        · exact Int.mul_nonneg h h
        · have := Int.mul_nonneg (show 0 ≤ -(dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) by omega)
                                 (show 0 ≤ -(dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) by omega)
          rw [Int.neg_mul_neg] at this; exact this
      have hdxp := Q.den_pos_int dx; have hdyp := Q.den_pos_int dy
      have hp := Int.mul_nonneg hsq
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hdxp hdxp) (Int.mul_pos hdxp hdxp))
                                   (Int.mul_pos hdyp hdyp)))
      grind
    have hM2 : Q.mk' 1 2 * Q.sq dx ≤ Q.mk' 1 2 * Q.one * Q.sq M :=
      Q.le_of_eqv_right (Q.eqv_symm (hhalf_one _))
        (Q.mul_le_mul_of_nonneg_left (by decide) (hsq_le dx M (Q.le_max_left _ _)))
    have hrem_le := Q.le_of_eqv_left (hrem_split x z)
      (Q.le_trans (Q.add_le_add hpsi' (Q.le_refl _)) (Q.le_trans halg hM2))
    let A := fWitnessA z
    let B := fWitnessA x + Vec2.dot (gradWitnessA x) (Vec2.sub z x)
    let C := Q.mk' 1 2 * Q.one * Q.sq M
    change (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (C.den : Int) ≤ C.num * ((A.den * B.den : Nat) : Int) at hrem_le
    change A.num * ((B.den * C.den : Nat) : Int) ≤ (B.num * (C.den : Int) + C.num * (B.den : Int)) * (A.den : Int)
    simp only [Int.natCast_mul] at hrem_le ⊢; grind
  · intro x z
    let dx := z.x - x.x; let dy := z.y - x.y; let M := Vec2.linf (Vec2.sub z x)
    have hpsi := Q.le_trans (Q.neg_le_abs_self _) (psiRoof_quad_bounds (x.x + x.y) (z.x + z.y))
    have hsq_ts : Q.eqv (Q.mk' 1 8 * Q.sq ((z.x + z.y) - (x.x + x.y))) (Q.mk' 1 8 * Q.sq (dx + dy)) := by
      unfold dx dy Q.eqv Q.sq Q.mk'
      change (1 * (((z.x.num * (z.y.den : Int) + z.y.num * (z.x.den : Int)) * ((x.x.den * x.y.den : Nat) : Int)
                    + (-(x.x.num * (x.y.den : Int) + x.y.num * (x.x.den : Int))) * ((z.x.den * z.y.den : Nat) : Int))
                   * ((z.x.num * (z.y.den : Int) + z.y.num * (z.x.den : Int)) * ((x.x.den * x.y.den : Nat) : Int)
                    + (-(x.x.num * (x.y.den : Int) + x.y.num * (x.x.den : Int))) * ((z.x.den * z.y.den : Nat) : Int))))
             * ((8 * (((z.x.den * x.x.den) * (z.y.den * x.y.den)) * ((z.x.den * x.x.den) * (z.y.den * x.y.den))) : Nat) : Int)
           = (1 * (((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)) * ((z.y.den * x.y.den : Nat) : Int)
                    + (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int)) * ((z.x.den * x.x.den : Nat) : Int))
                   * ((z.x.num * (x.x.den : Int) + (-x.x.num) * (z.x.den : Int)) * ((z.y.den * x.y.den : Nat) : Int)
                    + (z.y.num * (x.y.den : Int) + (-x.y.num) * (z.y.den : Int)) * ((z.x.den * x.x.den : Nat) : Int))))
             * ((8 * (((z.x.den * z.y.den) * (x.x.den * x.y.den)) * ((z.x.den * z.y.den) * (x.x.den * x.y.den))) : Nat) : Int)
      simp only [Int.natCast_mul, show ((8 : Nat) : Int) = 8 from rfl]; grind
    have hpsi_lo : -(Q.mk' 1 8 * Q.sq (dx + dy)) ≤ psiRoof (z.x + z.y) - psiRoof (x.x + x.y) - dpsiRoof (x.x + x.y) * ((z.x + z.y) - (x.x + x.y)) := by
      have h1 := Q.neg_le_neg (Q.le_of_eqv_right hsq_ts hpsi)
      have hnn : ∀ a : Q, Q.eqv (-(-a)) a := fun a => by
        unfold Q.eqv; change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int); rw [Int.neg_neg]
      exact Q.le_of_eqv_right (hnn _) h1
    -- Key 1-line identity: -(1/2) dy^2 <= -(1/8)(dx+dy)^2 + (1/4)(dx^2 - dy^2)!
    have halg : -(Q.mk' 1 2 * Q.sq dy) ≤ -(Q.mk' 1 8 * Q.sq (dx + dy)) + Q.mk' 1 4 * (Q.sq dx - Q.sq dy) := by
      unfold Q.sq Q.mk'
      change (-(1 * (dy.num * dy.num)))
             * (((8 * ((dx.den * dy.den) * (dx.den * dy.den))) * (4 * ((dx.den * dx.den) * (dy.den * dy.den))) : Nat) : Int)
           ≤ ((-(1 * ((dx.num * (dy.den : Int) + dy.num * (dx.den : Int)) * (dx.num * (dy.den : Int) + dy.num * (dx.den : Int)))))
              * ((4 * ((dx.den * dx.den) * (dy.den * dy.den)) : Nat) : Int)
              + (1 * ((dx.num * dx.num) * ((dy.den * dy.den : Nat) : Int) + (-(dy.num * dy.num)) * ((dx.den * dx.den : Nat) : Int)))
              * ((8 * ((dx.den * dy.den) * (dx.den * dy.den)) : Nat) : Int))
             * ((2 * (dy.den * dy.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((4 : Nat) : Int) = 4 from rfl,
        show ((8 : Nat) : Int) = 8 from rfl]
      have hsq : 0 ≤ (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) * (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) := by
        rcases Int.le_total 0 (dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) with h | h
        · exact Int.mul_nonneg h h
        · have := Int.mul_nonneg (show 0 ≤ -(dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) by omega)
                                 (show 0 ≤ -(dx.num * (dy.den : Int) - dy.num * (dx.den : Int)) by omega)
          rw [Int.neg_mul_neg] at this; exact this
      have hdxp := Q.den_pos_int dx; have hdyp := Q.den_pos_int dy
      have hp := Int.mul_nonneg hsq
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos hdxp hdxp)
                                   (Int.mul_pos (Int.mul_pos hdyp hdyp) (Int.mul_pos hdyp hdyp))))
      grind
    have hM2 : -(Q.mk' 1 2 * Q.one * Q.sq M) ≤ -(Q.mk' 1 2 * Q.sq dy) :=
      Q.neg_le_neg (Q.le_of_eqv_right (Q.eqv_symm (hhalf_one _))
        (Q.mul_le_mul_of_nonneg_left (by decide) (hsq_le dy M (Q.le_max_right _ _))))
    have hrem_ge := Q.le_of_eqv_right (Q.eqv_symm (hrem_split x z))
      (Q.le_trans hM2 (Q.le_trans halg (Q.add_le_add hpsi_lo (Q.le_refl _))))
    let A := fWitnessA z
    let B := fWitnessA x + Vec2.dot (gradWitnessA x) (Vec2.sub z x)
    let C := Q.mk' 1 2 * Q.one * Q.sq M
    change (-C.num) * ((A.den * B.den : Nat) : Int) ≤ (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (C.den : Int) at hrem_ge
    change (B.num * (C.den : Int) + (-C.num) * (B.den : Int)) * (A.den : Int) ≤ A.num * ((B.den * C.den : Nat) : Int)
    simp only [Int.natCast_mul] at hrem_ge ⊢; grind

/-- THEOREM 4(c) — Witness A Strictly Refutes the Naive Euclidean Nonconvex Interpolation Bound:
    At p1 = (0, 0), p2 = (1, 1), fWitnessA gives LHS = 1/4 > 0 = (1/4)||p2-p1||_inf^2 - (1/4)||g2-g1||_1^2! -/
theorem thm4_witnessA_refutes_euclidean_bound :
    let p1 : Vec2 := ⟨0, 0⟩
    let p2 : Vec2 := ⟨1, 1⟩
    let g1 := gradWitnessA p1
    let g2 := gradWitnessA p2
    let lhs := fWitnessA p2 - fWitnessA p1 - Q.mk' 1 2 * Vec2.dot (Vec2.add g1 g2) (Vec2.sub p2 p1)
    let eucl_rhs := Q.mk' 1 4 * Q.sq (Vec2.linf (Vec2.sub p2 p1)) - Q.mk' 1 4 * Q.sq (Vec2.l1 (Vec2.sub g2 g1))
    Q.eqv lhs (Q.mk' 1 4) ∧ Q.eqv eucl_rhs Q.zero ∧ eucl_rhs < lhs := by
  decide

/-! ### Witness B: Universal Banach Schwarz Obstruction |alpha| <= 1/2 & Exact Attainment f_B(x,y) = xy/2 -/

/-- THEOREM 4(d) — Universal Banach Schwarz Obstruction in (R^2, ||.||_inf):
    For EVERY 1-smooth (f, g) on (R^2, ||.||_inf) with g(0,0) = (0,0) and g(1,0) = (0, alpha),
    we MUST have |alpha| <= 1/2 (factor-of-2 sharper than naive Lipschitz |alpha| <= 1)! -/
theorem thm4_banach_schwarz_obstruction
    (f : Vec2 → Q) (g : Vec2 → Vec2)
    (hs : IsSmoothQuadBoundsLInf Q.one f g)
    (alpha : Q)
    (hg0 : g ⟨0, 0⟩ = ⟨0, 0⟩)
    (hg1 : g ⟨1, 0⟩ = ⟨0, alpha⟩) :
    Q.abs alpha ≤ Q.mk' 1 2 := by
  -- Apply thm4_banach_midpoint_conjugate_sound forward (x=(0,0), y=(1,0), w=(0, 1/2))
  -- and backward (x=(1,0), y=(0,0), w=(0, -1/2))!
  have hfwd := thm4_banach_midpoint_conjugate_sound Q.one f g hs ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, Q.mk' 1 2⟩
  have hbwd := thm4_banach_midpoint_conjugate_sound Q.one f g hs ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, Q.mk' (-1) 2⟩
  rw [hg0, hg1] at hfwd hbwd
  -- Also apply forward with w = (0, -1/2) and backward with w = (0, 1/2) to cover both signs of alpha!
  have hfwd2 := thm4_banach_midpoint_conjugate_sound Q.one f g hs ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, Q.mk' (-1) 2⟩
  have hbwd2 := thm4_banach_midpoint_conjugate_sound Q.one f g hs ⟨1, 0⟩ ⟨0, 0⟩ ⟨0, Q.mk' 1 2⟩
  rw [hg0, hg1] at hfwd2 hbwd2
  -- Simplify each bound:
  -- hfwd: f(1,0) - f(0,0) <= -(alpha/2) + 1/4
  -- hbwd: f(0,0) - f(1,0) <= -(alpha/2) + 1/4  => adding gives 0 <= -alpha + 1/2 => alpha <= 1/2!
  -- hfwd2: f(1,0) - f(0,0) <= +(alpha/2) + 1/4
  -- hbwd2: f(0,0) - f(1,0) <= +(alpha/2) + 1/4 => adding gives 0 <= +alpha + 1/2 => -alpha <= 1/2!
  have h_pos_bound : alpha ≤ Q.mk' 1 2 := by
    have hsum := Q.add_le_add hfwd hbwd
    let f0 := f ⟨0, 0⟩; let f1 := f ⟨1, 0⟩
    -- Directly verify in Z after evaluating concrete Vec2 constants!
    -- Even cleaner: reduce LHS == 0 and RHS == 1/2 - alpha via Q.eqv!
    have hL : Q.eqv
        ((f1 - f0 - Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))
         + (f0 - f1 - Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)))
        Q.zero := by
      -- Notice both dots vanish identically because first coord of g's is 0 and second coord of d's is 0!
      have hd1 : Q.eqv (Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) Q.zero := by
        unfold Vec2.dot Vec2.add Vec2.sub Q.eqv Q.zero
        change (((0 * 1 + 0 * 1) * (1 * 1 + (-0) * 1) * ((1 * alpha.den * (1 * 1) : Nat) : Int)
                 + (0 * (alpha.den : Int) + alpha.num * 1) * (0 * 1 + (-0) * 1) * ((1 * 1 * (1 * 1) : Nat) : Int)) * 1)
             = 0 * (((1 * 1 * (1 * 1)) * ((1 * alpha.den) * (1 * 1)) : Nat) : Int)
        grind
      have hd2 : Q.eqv (Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) Q.zero := by
        unfold Vec2.dot Vec2.add Vec2.sub Q.eqv Q.zero
        change (((0 * 1 + 0 * 1) * (0 * 1 + (-1) * 1) * (((alpha.den * 1) * (1 * 1) : Nat) : Int)
                 + (alpha.num * 1 + 0 * (alpha.den : Int)) * (0 * 1 + (-0) * 1) * ((1 * 1 * (1 * 1) : Nat) : Int)) * 1)
             = 0 * (((1 * 1 * (1 * 1)) * ((alpha.den * 1) * (1 * 1)) : Nat) : Int)
        grind
      let d1 := Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)
      let d2 := Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)
      have hd1' : d1.num = 0 := by
        have hz := Q.eqv_zero_num hd1
        change 1 * (Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)).num = 0; omega
      have hd2' : d2.num = 0 := by
        have hz := Q.eqv_zero_num hd2
        change 1 * (Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)).num = 0; omega
      unfold Q.eqv Q.zero
      change (((f1.num * (f0.den : Int) + (-f0.num) * (f1.den : Int)) * (d1.den : Int) + (-d1.num) * ((f1.den * f0.den : Nat) : Int))
              * (((f0.den * f1.den) * d2.den : Nat) : Int)
              + ((f0.num * (f1.den : Int) + (-f1.num) * (f0.den : Int)) * (d2.den : Int) + (-d2.num) * ((f0.den * f1.den : Nat) : Int))
              * (((f1.den * f0.den) * d1.den : Nat) : Int)) * 1
           = 0 * ((((f1.den * f0.den) * d1.den) * ((f0.den * f1.den) * d2.den) : Nat) : Int)
      rw [hd1', hd2']
      simp only [Int.natCast_mul]; grind
    have hR : Q.eqv
        ((-(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' 1 2⟩)
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' 1 2⟩))
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)))))
         + (-(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' (-1) 2⟩)
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))))
        (Q.mk' 1 2 - alpha) := by
      -- Evaluate concrete norm terms to 1/8 each!
      have hn1 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' 1 2⟩))) (Q.mk' 1 8) := by decide
      have hn2 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))))) (Q.mk' 1 8) := by decide
      have hn3 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))) (Q.mk' 1 8) := by decide
      have hn4 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))) (Q.mk' 1 8) := by decide
      have hdot1 : Q.eqv (-(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' 1 2⟩)) (Q.mk' (-1) 2 * alpha) := by
        unfold Vec2.dot Vec2.sub Q.eqv Q.mk'
        change (-((0 * 1 + (-0) * 1) * 0 * (((alpha.den * 1) * 2 : Nat) : Int)
                  + (alpha.num * 1 + (-0) * (alpha.den : Int)) * 1 * (((1 * 1) * 1 : Nat) : Int)))
               * ((2 * alpha.den : Nat) : Int)
             = ((-1) * alpha.num) * ((((1 * 1) * 1) * ((alpha.den * 1) * 2) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
      have hdot2 : Q.eqv (-(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' (-1) 2⟩)) (Q.mk' (-1) 2 * alpha) := by
        unfold Vec2.dot Vec2.sub Q.eqv Q.mk'
        change (-((0 * 1 + (-0) * 1) * 0 * (((1 * alpha.den) * 2 : Nat) : Int)
                  + (0 * (alpha.den : Int) + (-alpha.num) * 1) * (-1) * (((1 * 1) * 1 : Nat) : Int)))
               * ((2 * alpha.den : Nat) : Int)
             = ((-1) * alpha.num) * ((((1 * 1) * 1) * ((1 * alpha.den) * 2) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
      let d1 := -(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' 1 2⟩)
      let d2 := -(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' (-1) 2⟩)
      let p1 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' 1 2⟩))
      let p2 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))))
      let p3 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))
      let p4 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))
      have hsum1 : Q.eqv (d1 + p1 + p2) (Q.mk' (-1) 2 * alpha + Q.mk' 1 8 + Q.mk' 1 8) :=
        Q.add_eqv_congr (Q.add_eqv_congr hdot1 hn1) hn2
      have hsum2 : Q.eqv (d2 + p3 + p4) (Q.mk' (-1) 2 * alpha + Q.mk' 1 8 + Q.mk' 1 8) :=
        Q.add_eqv_congr (Q.add_eqv_congr hdot2 hn3) hn4
      apply Q.eqv_trans (Q.add_eqv_congr hsum1 hsum2)
      unfold Q.eqv Q.mk'
      change (((((-1) * alpha.num) * 8 + 1 * ((2 * alpha.den : Nat) : Int)) * 8 + 1 * (((2 * alpha.den) * 8 : Nat) : Int))
              * ((((2 * alpha.den) * 8) * 8 : Nat) : Int)
              + ((((-1) * alpha.num) * 8 + 1 * ((2 * alpha.den : Nat) : Int)) * 8 + 1 * (((2 * alpha.den) * 8 : Nat) : Int))
              * ((((2 * alpha.den) * 8) * 8 : Nat) : Int))
             * ((2 * alpha.den : Nat) : Int)
           = (1 * (alpha.den : Int) + (-alpha.num) * 2)
             * (((((2 * alpha.den) * 8) * 8) * (((2 * alpha.den) * 8) * 8) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((8 : Nat) : Int) = 8 from rfl]
      grind
    exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_left (Q.eqv_symm hL) (Q.le_of_eqv_right hR hsum))
  have h_neg_bound : -alpha ≤ Q.mk' 1 2 := by
    have hsum := Q.add_le_add hfwd2 hbwd2
    let f0 := f ⟨0, 0⟩; let f1 := f ⟨1, 0⟩
    have hL : Q.eqv
        ((f1 - f0 - Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))
         + (f0 - f1 - Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)))
        Q.zero := by
      have hd1 : Q.eqv (Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) Q.zero := by
        unfold Vec2.dot Vec2.add Vec2.sub Q.eqv Q.zero
        change (((0 * 1 + 0 * 1) * (1 * 1 + (-0) * 1) * ((1 * alpha.den * (1 * 1) : Nat) : Int)
                 + (0 * (alpha.den : Int) + alpha.num * 1) * (0 * 1 + (-0) * 1) * ((1 * 1 * (1 * 1) : Nat) : Int)) * 1)
             = 0 * (((1 * 1 * (1 * 1)) * ((1 * alpha.den) * (1 * 1)) : Nat) : Int)
        grind
      have hd2 : Q.eqv (Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) Q.zero := by
        unfold Vec2.dot Vec2.add Vec2.sub Q.eqv Q.zero
        change (((0 * 1 + 0 * 1) * (0 * 1 + (-1) * 1) * (((alpha.den * 1) * (1 * 1) : Nat) : Int)
                 + (alpha.num * 1 + 0 * (alpha.den : Int)) * (0 * 1 + (-0) * 1) * ((1 * 1 * (1 * 1) : Nat) : Int)) * 1)
             = 0 * (((1 * 1 * (1 * 1)) * ((alpha.den * 1) * (1 * 1)) : Nat) : Int)
        grind
      let d1 := Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)
      let d2 := Q.mk' 1 2 * Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)
      have hd1' : d1.num = 0 := by
        have hz := Q.eqv_zero_num hd1
        change 1 * (Vec2.dot (Vec2.add ⟨0, 0⟩ ⟨0, alpha⟩) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)).num = 0; omega
      have hd2' : d2.num = 0 := by
        have hz := Q.eqv_zero_num hd2
        change 1 * (Vec2.dot (Vec2.add ⟨0, alpha⟩ ⟨0, 0⟩) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)).num = 0; omega
      unfold Q.eqv Q.zero
      change (((f1.num * (f0.den : Int) + (-f0.num) * (f1.den : Int)) * (d1.den : Int) + (-d1.num) * ((f1.den * f0.den : Nat) : Int))
              * (((f0.den * f1.den) * d2.den : Nat) : Int)
              + ((f0.num * (f1.den : Int) + (-f1.num) * (f0.den : Int)) * (d2.den : Int) + (-d2.num) * ((f0.den * f1.den : Nat) : Int))
              * (((f1.den * f0.den) * d1.den : Nat) : Int)) * 1
           = 0 * ((((f1.den * f0.den) * d1.den) * ((f0.den * f1.den) * d2.den) : Nat) : Int)
      rw [hd1', hd2']; simp only [Int.natCast_mul]; grind
    have hR : Q.eqv
        ((-(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' (-1) 2⟩)
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)))))
         + (-(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' 1 2⟩)
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' 1 2⟩))
          + Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))))
        (Q.mk' 1 2 - (-alpha)) := by
      have hn1 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))) (Q.mk' 1 8) := by decide
      have hn2 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))))) (Q.mk' 1 8) := by decide
      have hn3 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' 1 2⟩))) (Q.mk' 1 8) := by decide
      have hn4 : Q.eqv (Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))) (Q.mk' 1 8) := by decide
      have hdot1 : Q.eqv (-(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' (-1) 2⟩)) (Q.mk' 1 2 * alpha) := by
        unfold Vec2.dot Vec2.sub Q.eqv Q.mk'
        change (-((0 * 1 + (-0) * 1) * 0 * (((alpha.den * 1) * 2 : Nat) : Int)
                  + (alpha.num * 1 + (-0) * (alpha.den : Int)) * (-1) * (((1 * 1) * 1 : Nat) : Int)))
               * ((2 * alpha.den : Nat) : Int)
             = (1 * alpha.num) * ((((1 * 1) * 1) * ((alpha.den * 1) * 2) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
      have hdot2 : Q.eqv (-(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' 1 2⟩)) (Q.mk' 1 2 * alpha) := by
        unfold Vec2.dot Vec2.sub Q.eqv Q.mk'
        change (-((0 * 1 + (-0) * 1) * 0 * (((1 * alpha.den) * 2 : Nat) : Int)
                  + (0 * (alpha.den : Int) + (-alpha.num) * 1) * 1 * (((1 * 1) * 1 : Nat) : Int)))
               * ((2 * alpha.den : Nat) : Int)
             = (1 * alpha.num) * ((((1 * 1) * 1) * ((1 * alpha.den) * 2) : Nat) : Int)
        simp only [Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl, show ((2 : Nat) : Int) = 2 from rfl]; grind
      let d1 := -(Vec2.dot (Vec2.sub ⟨0, alpha⟩ ⟨0, 0⟩) ⟨0, Q.mk' (-1) 2⟩)
      let d2 := -(Vec2.dot (Vec2.sub ⟨0, 0⟩ ⟨0, alpha⟩) ⟨0, Q.mk' 1 2⟩)
      let p1 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩)) ⟨0, Q.mk' (-1) 2⟩))
      let p2 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' (-1) 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨1, 0⟩ ⟨0, 0⟩))))
      let p3 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.add (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩)) ⟨0, Q.mk' 1 2⟩))
      let p4 := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub ⟨0, Q.mk' 1 2⟩ (Vec2.smul (Q.mk' 1 2) (Vec2.sub ⟨0, 0⟩ ⟨1, 0⟩))))
      have hsum1 : Q.eqv (d1 + p1 + p2) (Q.mk' 1 2 * alpha + Q.mk' 1 8 + Q.mk' 1 8) :=
        Q.add_eqv_congr (Q.add_eqv_congr hdot1 hn1) hn2
      have hsum2 : Q.eqv (d2 + p3 + p4) (Q.mk' 1 2 * alpha + Q.mk' 1 8 + Q.mk' 1 8) :=
        Q.add_eqv_congr (Q.add_eqv_congr hdot2 hn3) hn4
      apply Q.eqv_trans (Q.add_eqv_congr hsum1 hsum2)
      unfold Q.eqv Q.mk'
      change ((((1 * alpha.num) * 8 + 1 * ((2 * alpha.den : Nat) : Int)) * 8 + 1 * (((2 * alpha.den) * 8 : Nat) : Int))
              * ((((2 * alpha.den) * 8) * 8 : Nat) : Int)
              + (((1 * alpha.num) * 8 + 1 * ((2 * alpha.den : Nat) : Int)) * 8 + 1 * (((2 * alpha.den) * 8 : Nat) : Int))
              * ((((2 * alpha.den) * 8) * 8 : Nat) : Int))
             * ((2 * alpha.den : Nat) : Int)
           = (1 * (alpha.den : Int) + (-(-alpha.num)) * 2)
             * (((((2 * alpha.den) * 8) * 8) * (((2 * alpha.den) * 8) * 8) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((8 : Nat) : Int) = 8 from rfl]
      grind
    exact Q.sub_nonneg_iff.mp (Q.le_of_eqv_left (Q.eqv_symm hL) (Q.le_of_eqv_right hR hsum))
  exact Q.abs_le_of_bounds h_pos_bound h_neg_bound

/-- Witness B: f_B(x, y) = (1/2) x y attains the exact Schwarz threshold |alpha| = 1/2! -/
def gradWitnessB (p : Vec2) : Vec2 := ⟨Q.mk' 1 2 * p.y, Q.mk' 1 2 * p.x⟩

/-- Global universal 1-smoothness of Witness B: ||grad f_B(p) - grad f_B(q)||_1 <= ||p - q||_inf. -/
theorem thm4_witnessB_globally_1_smooth (p q : Vec2) :
    Vec2.l1 (Vec2.sub (gradWitnessB p) (gradWitnessB q)) ≤ Vec2.linf (Vec2.sub p q) := by
  let M := Vec2.linf (Vec2.sub p q)
  have hx : Q.abs (p.x - q.x) ≤ M := Q.le_max_left _ _
  have hy : Q.abs (p.y - q.y) ≤ M := Q.le_max_right _ _
  have h1 : Q.abs (Q.mk' 1 2 * p.y - Q.mk' 1 2 * q.y) ≤ Q.mk' 1 2 * M := by
    have heq : Q.eqv (Q.mk' 1 2 * p.y - Q.mk' 1 2 * q.y) (Q.mk' 1 2 * (p.y - q.y)) := by
      unfold Q.eqv
      change (1 * p.y.num * ((2 * q.y.den : Nat) : Int) + (-(1 * q.y.num)) * ((2 * p.y.den : Nat) : Int))
             * ((2 * (p.y.den * q.y.den) : Nat) : Int)
           = (1 * (p.y.num * (q.y.den : Int) + (-q.y.num) * (p.y.den : Int)))
             * (((2 * p.y.den) * (2 * q.y.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have habs : Q.abs (Q.mk' 1 2 * (p.y - q.y)) ≤ Q.mk' 1 2 * Q.abs (p.y - q.y) := by
      change ((1 * (p.y - q.y).num).natAbs : Int) * ((2 * (p.y - q.y).den : Nat) : Int)
           ≤ (1 * ((p.y - q.y).num.natAbs : Int)) * ((2 * (p.y - q.y).den : Nat) : Int)
      simp only [Int.one_mul]; exact Int.le_refl _
    have hcomm : Q.abs (Q.mk' 1 2 * p.y - Q.mk' 1 2 * q.y) ≤ Q.abs (Q.mk' 1 2 * (p.y - q.y)) :=
      Q.le_of_eqv (Q.abs_eqv_congr heq)
    exact Q.le_trans hcomm (Q.le_trans habs (Q.mul_le_mul_of_nonneg_left (by decide) hy))
  have h2 : Q.abs (Q.mk' 1 2 * p.x - Q.mk' 1 2 * q.x) ≤ Q.mk' 1 2 * M := by
    have heq : Q.eqv (Q.mk' 1 2 * p.x - Q.mk' 1 2 * q.x) (Q.mk' 1 2 * (p.x - q.x)) := by
      unfold Q.eqv
      change (1 * p.x.num * ((2 * q.x.den : Nat) : Int) + (-(1 * q.x.num)) * ((2 * p.x.den : Nat) : Int))
             * ((2 * (p.x.den * q.x.den) : Nat) : Int)
           = (1 * (p.x.num * (q.x.den : Int) + (-q.x.num) * (p.x.den : Int)))
             * (((2 * p.x.den) * (2 * q.x.den) : Nat) : Int)
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
    have habs : Q.abs (Q.mk' 1 2 * (p.x - q.x)) ≤ Q.mk' 1 2 * Q.abs (p.x - q.x) := by
      change ((1 * (p.x - q.x).num).natAbs : Int) * ((2 * (p.x - q.x).den : Nat) : Int)
           ≤ (1 * ((p.x - q.x).num.natAbs : Int)) * ((2 * (p.x - q.x).den : Nat) : Int)
      simp only [Int.one_mul]; exact Int.le_refl _
    have hcomm : Q.abs (Q.mk' 1 2 * p.x - Q.mk' 1 2 * q.x) ≤ Q.abs (Q.mk' 1 2 * (p.x - q.x)) :=
      Q.le_of_eqv (Q.abs_eqv_congr heq)
    exact Q.le_trans hcomm (Q.le_trans habs (Q.mul_le_mul_of_nonneg_left (by decide) hx))
  have hsum := Q.add_le_add h1 h2
  have hhalf : Q.eqv (Q.mk' 1 2 * M + Q.mk' 1 2 * M) M := by
    unfold Q.eqv
    change (1 * M.num * ((2 * M.den : Nat) : Int) + 1 * M.num * ((2 * M.den : Nat) : Int)) * (M.den : Int)
         = M.num * (((2 * M.den) * (2 * M.den) : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  exact Q.le_of_eqv_right hhalf hsum

/-- Witness B value: f_B(x, y) = (1/2) x y. -/
def fWitnessB (p : Vec2) : Q := Q.mk' 1 2 * p.x * p.y

/-- NON-VACUITY & ATTAINMENT: Witness B (f_B(x,y) = (1/2)xy) UNIVERSALLY satisfies
    `IsSmoothQuadBoundsLInf Q.one fWitnessB gradWitnessB` on ALL of Q^2,
    proving the smoothness predicate is non-vacuously inhabited AND attains |alpha| = 1/2! -/
theorem thm4_witnessB_satisfies_quad_bounds :
    IsSmoothQuadBoundsLInf Q.one fWitnessB gradWitnessB := by
  have hrem : ∀ x z : Vec2,
      Q.eqv (fWitnessB z - (fWitnessB x + Vec2.dot (gradWitnessB x) (Vec2.sub z x)))
            (Q.mk' 1 2 * ((z.x - x.x) * (z.y - x.y))) := by
    intro x z
    unfold fWitnessB gradWitnessB Vec2.dot Vec2.sub Q.eqv
    let ax := x.x; let ay := x.y; let bx := z.x; let by_ := z.y
    change ((1 * bx.num * by_.num) * (((2 * ax.den) * ay.den) * (((2 * ay.den) * (bx.den * ax.den)) * ((2 * ax.den) * (by_.den * ay.den))) : Nat)
            + (-((1 * ax.num * ay.num) * ((((2 * ay.den) * (bx.den * ax.den)) * ((2 * ax.den) * (by_.den * ay.den)) : Nat) : Int)
                 + ((1 * ay.num * (bx.num * (ax.den : Int) + (-ax.num) * (bx.den : Int)))
                    * (((2 * ax.den) * (by_.den * ay.den) : Nat) : Int)
                    + (1 * ax.num * (by_.num * (ay.den : Int) + (-ay.num) * (by_.den : Int)))
                    * (((2 * ay.den) * (bx.den * ax.den) : Nat) : Int))
                   * (((2 * ax.den) * ay.den : Nat) : Int))) * (((2 * bx.den) * by_.den : Nat) : Int))
           * ((2 * ((bx.den * ax.den) * (by_.den * ay.den)) : Nat) : Int)
         = (1 * ((bx.num * (ax.den : Int) + (-ax.num) * (bx.den : Int)) * (by_.num * (ay.den : Int) + (-ay.num) * (by_.den : Int))))
           * ((((2 * bx.den) * by_.den) * (((2 * ax.den) * ay.den) * (((2 * ay.den) * (bx.den * ax.den)) * ((2 * ax.den) * (by_.den * ay.den)))) : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  have hprod_le : ∀ a b : Q, Q.abs (a * b) ≤ Q.sq (Q.max (Q.abs a) (Q.abs b)) := by
    intro a b
    let M := Q.max (Q.abs a) (Q.abs b)
    have h1 : Q.abs a ≤ M := Q.le_max_left _ _
    have h2 : Q.abs b ≤ M := Q.le_max_right _ _
    have habs_mul : Q.eqv (Q.abs (a * b)) (Q.abs a * Q.abs b) := by
      unfold Q.eqv Q.abs
      change ((a.num * b.num).natAbs : Int) * ((a.den * b.den : Nat) : Int)
           = ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * ((a.den * b.den : Nat) : Int)
      have hn : ((a.num * b.num).natAbs : Int) = (a.num.natAbs : Int) * (b.num.natAbs : Int) := by
        rw [Int.natAbs_mul]; rfl
      rw [hn]
    have hmul := Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg a) h2)
                            (Q.mul_le_mul_of_nonneg_right h1 (Q.le_trans (Q.abs_nonneg a) h1))
    exact Q.le_of_eqv_left habs_mul hmul
  have hhalf_one : ∀ a : Q, Q.eqv (Q.mk' 1 2 * Q.one * a) (Q.mk' 1 2 * a) := by
    intro a; unfold Q.eqv Q.one
    change (1 * 1 * a.num) * ((2 * a.den : Nat) : Int) = (1 * a.num) * (((2 * 1) * a.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]; grind
  constructor
  · intro x z
    have h1 := Q.le_trans (Q.le_abs_self ((z.x - x.x) * (z.y - x.y))) (hprod_le (z.x - x.x) (z.y - x.y))
    have h2 := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 2 by decide) h1
    have h3 := Q.le_of_eqv_left (hrem x z) (Q.le_of_eqv_right (Q.eqv_symm (hhalf_one _)) h2)
    -- f z - (f x + dot) <= (1/2)*1*M^2  =>  f z <= (f x + dot) + (1/2)*1*M^2
    let A := fWitnessB z
    let B := fWitnessB x + Vec2.dot (gradWitnessB x) (Vec2.sub z x)
    let C := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub z x))
    change (A.num * (B.den : Int) + (-B.num) * (A.den : Int)) * (C.den : Int) ≤ C.num * ((A.den * B.den : Nat) : Int) at h3
    change A.num * ((B.den * C.den : Nat) : Int) ≤ (B.num * (C.den : Int) + C.num * (B.den : Int)) * (A.den : Int)
    simp only [Int.natCast_mul] at h3 ⊢; grind
  · intro x z
    have h1 := Q.le_trans (Q.neg_le_abs_self ((z.x - x.x) * (z.y - x.y))) (hprod_le (z.x - x.x) (z.y - x.y))
    have h2 := Q.mul_le_mul_of_nonneg_left (show Q.zero ≤ Q.mk' 1 2 by decide) h1
    have hneg_eq : Q.eqv (-(Q.mk' 1 2 * ((z.x - x.x) * (z.y - x.y)))) (Q.mk' 1 2 * (-((z.x - x.x) * (z.y - x.y)))) := by
      let p := (z.x - x.x) * (z.y - x.y)
      unfold Q.eqv; change (-(1 * p.num)) * ((2 * p.den : Nat) : Int) = (1 * (-p.num)) * ((2 * p.den : Nat) : Int); grind
    have h3 := Q.le_of_eqv_left hneg_eq h2
    have h4 := Q.le_of_eqv_right (Q.eqv_symm (hhalf_one _)) h3
    have hrem_neg : Q.eqv (-(fWitnessB z - (fWitnessB x + Vec2.dot (gradWitnessB x) (Vec2.sub z x))))
                          (-(Q.mk' 1 2 * ((z.x - x.x) * (z.y - x.y)))) := by
      let A := fWitnessB z - (fWitnessB x + Vec2.dot (gradWitnessB x) (Vec2.sub z x))
      let B := Q.mk' 1 2 * ((z.x - x.x) * (z.y - x.y))
      have hr := hrem x z; unfold Q.eqv at hr ⊢
      change (-A.num) * (B.den : Int) = (-B.num) * (A.den : Int); grind
    have h5 := Q.le_of_eqv_left hrem_neg h4
    let A := fWitnessB z
    let B := fWitnessB x + Vec2.dot (gradWitnessB x) (Vec2.sub z x)
    let C := Q.mk' 1 2 * Q.one * Q.sq (Vec2.linf (Vec2.sub z x))
    change (-(A.num * (B.den : Int) + (-B.num) * (A.den : Int))) * (C.den : Int) ≤ C.num * ((A.den * B.den : Nat) : Int) at h5
    change (B.num * (C.den : Int) + (-C.num) * (B.den : Int)) * (A.den : Int) ≤ A.num * ((B.den * C.den : Nat) : Int)
    simp only [Int.natCast_mul] at h5 ⊢; grind

/-- Exact evaluation of Witness B attaining the Banach Schwarz bound |alpha| = 1/2
    AND primal witness w* = (0, 1/2) certifying Phi_{l_inf, 1}((1,0), (0,1)) <= -1/4 < 0. -/
theorem thm4_witnessB_attains_schwarz_and_phi_negative :
    Q.eqv (gradWitnessB ⟨0, 0⟩).x Q.zero
    ∧ Q.eqv (gradWitnessB ⟨0, 0⟩).y Q.zero
    ∧ Q.eqv (gradWitnessB ⟨1, 0⟩).x Q.zero
    ∧ Q.eqv (gradWitnessB ⟨1, 0⟩).y (Q.mk' 1 2)
    ∧ let d : Vec2 := ⟨1, 0⟩
      let v : Vec2 := ⟨0, 1⟩
      let w : Vec2 := ⟨0, Q.mk' 1 2⟩
      let half_d := Vec2.smul (Q.mk' 1 2) d
      let phi_upper := -(Vec2.dot v w)
        + Q.mk' 1 2 * Q.sq (Vec2.linf (Vec2.add half_d w))
        + Q.mk' 1 2 * Q.sq (Vec2.linf (Vec2.sub w half_d))
      Q.eqv phi_upper (Q.mk' (-1) 4) ∧ phi_upper < Q.zero := by
  decide

end NonconvexPhi
end BanachPEP
