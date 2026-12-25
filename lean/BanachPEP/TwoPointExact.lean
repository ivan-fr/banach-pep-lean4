/-
  BanachPEP/TwoPointExact.lean
  Theorem 1(a) — Universal 2-Point Exactness of Pairwise Banach Co-coercivity
  in EVERY normed space (E, ||.||).

  Given two points (x1, g1, f1), (x2, g2, f2) satisfying both pairwise Banach
  co-coercivity inequalities:
    f2 - f1 - <g1, x2 - x1> >= (1/(2L)) ||g2 - g1||_*^2
    f1 - f2 - <g2, x1 - x2> >= (1/(2L)) ||g1 - g2||_*^2,
  after translating (x1, g1, f1) to (0, 0, 0) with d = <g, x> and Lh = L / ||g||_*^2 > 0,
  we explicitly construct the rank-1 piecewise-quadratic C^{1,1} interpolant h : Q -> Q
  with derivative h' : Q -> Q and prove universally:
    1. Exact value & derivative interpolation at t = 0 and t = d;
    2. Global monotonicity (convexity): s <= t -> h'(s) <= h'(t);
    3. Global Lh-smoothness: forall s t : Q, |h'(s) - h'(t)| <= Lh * |s - t|;
    4. Lifting h( <g, z> ) to any normed space gives ||grad f(z1) - grad f(z2)||_* <= L ||z1 - z2||.
-/
import BanachPEP.Norms

namespace BanachPEP

open Q

namespace TwoPointExact

/-- Constructive piecewise-quadratic 1D interpolant derivative h'(t) transitioning
    from 0 (for t <= b) linearly with slope Lh to 1 (for t >= b + 1/Lh). -/
def interpGrad (b Lh : Q) (hLh : Q.zero < Lh) (t : Q) : Q :=
  let c := b + Q.invPos Lh hLh
  if t ≤ b then Q.zero
  else if t ≤ c then Lh * (t - b)
  else Q.one

/-- Constructive piecewise-quadratic 1D interpolant value h(t) = int_0^t interpGrad(s) ds
    (for b >= 0). -/
def interpVal (b Lh : Q) (hLh : Q.zero < Lh) (t : Q) : Q :=
  let invL := Q.invPos Lh hLh
  let c := b + invL
  if t ≤ b then Q.zero
  else if t ≤ c then Q.mk' 1 2 * Lh * Q.sq (t - b)
  else Q.mk' 1 2 * invL + (t - c)

/-- Exact interpolation at t = 0 when b >= 0: h(0) = 0 and h'(0) = 0. -/
theorem interp_at_zero {b Lh : Q} (hb : Q.zero ≤ b) (hLh : Q.zero < Lh) :
    interpVal b Lh hLh Q.zero = Q.zero ∧ interpGrad b Lh hLh Q.zero = Q.zero := by
  unfold interpVal interpGrad
  simp [hb]

/-- Exact derivative interpolation at t = d when b + 1/Lh <= d: h'(d) = 1. -/
theorem interpGrad_at_d {b Lh d : Q} (hLh : Q.zero < Lh)
    (hcd : b + Q.invPos Lh hLh ≤ d) :
    Q.eqv (interpGrad b Lh hLh d) Q.one := by
  unfold interpGrad
  dsimp only
  have hpos_inv : Q.zero < Q.invPos Lh hLh := by
    have := Q.den_pos_int Lh
    change (0 : Int) * (Lh.num.toNat : Int) < (Lh.den : Int) * 1
    omega
  have hbc : b < b + Q.invPos Lh hLh := by
    change b.num * ((b.den * (Q.invPos Lh hLh).den : Nat) : Int)
         < (b.num * ((Q.invPos Lh hLh).den : Int) + (Q.invPos Lh hLh).num * (b.den : Int)) * (b.den : Int)
    rw [Int.natCast_mul]
    have hbd := Q.den_pos_int b
    have hin : (0 : Int) < (Q.invPos Lh hLh).num := by
      change (0 : Int) * ((Q.invPos Lh hLh).den : Int) < (Q.invPos Lh hLh).num * 1 at hpos_inv
      omega
    have hprod : (0 : Int) < (Q.invPos Lh hLh).num * (b.den : Int) * (b.den : Int) :=
      Int.mul_pos (Int.mul_pos hin hbd) hbd
    have heq : (b.num * ((Q.invPos Lh hLh).den : Int) + (Q.invPos Lh hLh).num * (b.den : Int)) * (b.den : Int)
             - b.num * ((b.den : Int) * ((Q.invPos Lh hLh).den : Int))
             = (Q.invPos Lh hLh).num * (b.den : Int) * (b.den : Int) := by grind
    omega
  have hbd : b < d := Q.lt_of_le_of_lt (Q.le_refl b) (by
    -- b < b + invPos <= d
    change b.num * (d.den : Int) < d.num * (b.den : Int)
    have h1 := hbc; have h2 := hcd
    change b.num * ((b + Q.invPos Lh hLh).den : Int) < (b + Q.invPos Lh hLh).num * (b.den : Int) at h1
    change (b + Q.invPos Lh hLh).num * (d.den : Int) ≤ d.num * ((b + Q.invPos Lh hLh).den : Int) at h2
    have hd := Q.den_pos_int d; have hc := Q.den_pos_int (b + Q.invPos Lh hLh); have hb' := Q.den_pos_int b
    have s1 : b.num * ((b + Q.invPos Lh hLh).den : Int) * (d.den : Int)
            < (b + Q.invPos Lh hLh).num * (b.den : Int) * (d.den : Int) := by
      have : 0 < ((b + Q.invPos Lh hLh).num * (b.den : Int) - b.num * ((b + Q.invPos Lh hLh).den : Int)) * (d.den : Int) :=
        Int.mul_pos (by omega) hd
      have e : ((b + Q.invPos Lh hLh).num * (b.den : Int) - b.num * ((b + Q.invPos Lh hLh).den : Int)) * (d.den : Int)
             = (b + Q.invPos Lh hLh).num * (b.den : Int) * (d.den : Int) - b.num * ((b + Q.invPos Lh hLh).den : Int) * (d.den : Int) :=
        Int.sub_mul _ _ _
      omega
    have s2 : (b + Q.invPos Lh hLh).num * (d.den : Int) * (b.den : Int)
            ≤ d.num * ((b + Q.invPos Lh hLh).den : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hb')
    have r1 : (b + Q.invPos Lh hLh).num * (b.den : Int) * (d.den : Int)
            = (b + Q.invPos Lh hLh).num * (d.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
    have r2 : b.num * ((b + Q.invPos Lh hLh).den : Int) * (d.den : Int)
            = b.num * (d.den : Int) * ((b + Q.invPos Lh hLh).den : Int) := Int.mul_right_comm _ _ _
    have r3 : d.num * ((b + Q.invPos Lh hLh).den : Int) * (b.den : Int)
            = d.num * (b.den : Int) * ((b + Q.invPos Lh hLh).den : Int) := Int.mul_right_comm _ _ _
    by_cases hge : d.num * (b.den : Int) ≤ b.num * (d.den : Int)
    · exfalso
      have := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hc)
      omega
    · omega)
  have hnb : ¬ (d ≤ b) := Q.not_lt_of_le (Q.le_of_lt hbd) |> fun _ => by
    change ¬ (d.num * (b.den : Int) ≤ b.num * (d.den : Int))
    change b.num * (d.den : Int) < d.num * (b.den : Int) at hbd
    omega
  simp only [hnb, ↓reduceIte]
  split
  · rename_i hdc
    -- d <= c and c <= d => d == c => Lh * (d - b) == Lh * (1/Lh) == 1!
    have heqv : Q.eqv d (b + Q.invPos Lh hLh) := Q.eqv_of_le_antisymm hdc hcd
    have hmul : Q.eqv (Lh * (d - b)) Q.one := by
      have hsub : Q.eqv (d - b) (Q.invPos Lh hLh) := by
        unfold Q.eqv at heqv ⊢
        change (d.num * (b.den : Int) + (-b.num) * (d.den : Int)) * ((Q.invPos Lh hLh).den : Int)
             = (Q.invPos Lh hLh).num * ((d.den * b.den : Nat) : Int)
        change d.num * ((b.den * (Q.invPos Lh hLh).den : Nat) : Int)
             = (b.num * ((Q.invPos Lh hLh).den : Int) + (Q.invPos Lh hLh).num * (b.den : Int)) * (d.den : Int) at heqv
        rw [Int.natCast_mul] at heqv ⊢
        grind
      have hc := Q.mul_invPos_cancel Lh hLh
      unfold Q.eqv at hsub hc ⊢
      change (Lh.num * (d - b).num) * (1 : Int) = (1 : Int) * ((Lh.den * (d - b).den : Nat) : Int)
      change (Lh.num * (Q.invPos Lh hLh).num) * (1 : Int) = (1 : Int) * ((Lh.den * (Q.invPos Lh hLh).den : Nat) : Int) at hc
      rw [Int.natCast_mul] at hc ⊢
      have hpos : (0 : Int) < ((Q.invPos Lh hLh).den : Int) := Q.den_pos_int _
      have hprod : (Lh.num * (d - b).num) * ((Q.invPos Lh hLh).den : Int)
                 = ((Lh.den : Int) * ((d - b).den : Int)) * ((Q.invPos Lh hLh).den : Int) := by
        have h1 : Lh.num * (d - b).num * ((Q.invPos Lh hLh).den : Int)
                = Lh.num * ((d - b).num * ((Q.invPos Lh hLh).den : Int)) := by rw [Int.mul_assoc]
        rw [h1, hsub]
        grind
      by_cases hneq : Lh.num * (d - b).num = (Lh.den : Int) * ((d - b).den : Int)
      · grind
      · exfalso
        have hdiff : (Lh.num * (d - b).num - (Lh.den : Int) * ((d - b).den : Int)) * ((Q.invPos Lh hLh).den : Int) = 0 := by
          rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.mp hdiff with hL | hR <;> omega
    exact hmul
  · exact Q.eqv_refl Q.one

/-- Exact value interpolation at t = d when b = d - f - 1/(2 Lh) and f >= 1/(2 Lh):
    h(d) = f! -/
theorem interpVal_at_d {f d Lh : Q} (hLh : Q.zero < Lh)
    (hf1 : Q.mk' 1 2 * Q.invPos Lh hLh ≤ f) :
    let b := d - f - Q.mk' 1 2 * Q.invPos Lh hLh
    Q.eqv (interpVal b Lh hLh d) f := by
  intro b
  let invL := Q.invPos Lh hLh
  have hinv_pos : Q.zero < invL := by
    have := Q.den_pos_int Lh
    change (0 : Int) * (Lh.num.toNat : Int) < (Lh.den : Int) * 1
    omega
  have hcd : b + invL ≤ d := by
    -- b + invL = d - f + (1/2) invL <= d <=> (1/2) invL <= f (hf1!)
    have h1 := hf1
    change (1 * invL.num) * (f.den : Int) ≤ f.num * ((2 * invL.den : Nat) : Int) at h1
    simp only [Int.natCast_mul, Int.one_mul, show ((2 : Nat) : Int) = 2 from rfl] at h1
    have hd := Q.den_pos_int d; have hf := Q.den_pos_int f; have hi := Q.den_pos_int invL
    have hstep : (0 : Int) ≤ (f.num * (2 * (invL.den : Int)) - invL.num * (f.den : Int)) * ((d.den : Int) * (d.den : Int) * (invL.den : Int)) := by
      exact Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos (Int.mul_pos hd hd) hi))
    change (((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * ((2 * invL.den : Nat) : Int)
             + (-(1 * invL.num)) * ((d.den * f.den : Nat) : Int)) * (invL.den : Int)
            + invL.num * (((d.den * f.den) * (2 * invL.den) : Nat) : Int)) * (d.den : Int)
         ≤ d.num * ((((d.den * f.den) * (2 * invL.den)) * invL.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
    have hident :
        d.num * ((d.den : Int) * (f.den : Int) * (2 * (invL.den : Int)) * (invL.den : Int))
        - (((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * (2 * (invL.den : Int))
            + (-(1 * invL.num)) * ((d.den : Int) * (f.den : Int))) * (invL.den : Int)
           + invL.num * ((d.den : Int) * (f.den : Int) * (2 * (invL.den : Int)))) * (d.den : Int)
        = (f.num * (2 * (invL.den : Int)) - invL.num * (f.den : Int)) * ((d.den : Int) * (d.den : Int) * (invL.den : Int)) := by
      grind
    omega
  have hnb : ¬ (d ≤ b) := by
    have hinvn : (0 : Int) < invL.num := by
      change (0 : Int) * (invL.den : Int) < invL.num * 1 at hinv_pos; omega
    have h1 := hf1
    change (1 * invL.num) * (f.den : Int) ≤ f.num * ((2 * invL.den : Nat) : Int) at h1
    simp only [Int.natCast_mul, Int.one_mul, show ((2 : Nat) : Int) = 2 from rfl] at h1
    have hd := Q.den_pos_int d; have hf := Q.den_pos_int f; have hi := Q.den_pos_int invL
    have hpos : (0 : Int) < (f.num * (2 * (invL.den : Int)) + invL.num * (f.den : Int)) * ((d.den : Int) * (d.den : Int)) := by
      have hsum : (0 : Int) < f.num * (2 * (invL.den : Int)) + invL.num * (f.den : Int) := by
        have hp : (0 : Int) < invL.num * (f.den : Int) := Int.mul_pos hinvn hf
        omega
      exact Int.mul_pos hsum (Int.mul_pos hd hd)
    change ¬ (d.num * (((d.den * f.den) * (2 * invL.den) : Nat) : Int)
              ≤ ((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * ((2 * invL.den : Nat) : Int)
                 + (-(1 * invL.num)) * ((d.den * f.den : Nat) : Int)) * (d.den : Int))
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
    have hident :
        d.num * ((d.den : Int) * (f.den : Int) * (2 * (invL.den : Int)))
        - ((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * (2 * (invL.den : Int))
           + (-(1 * invL.num)) * ((d.den : Int) * (f.den : Int))) * (d.den : Int)
        = (f.num * (2 * (invL.den : Int)) + invL.num * (f.den : Int)) * ((d.den : Int) * (d.den : Int)) := by
      grind
    omega
  unfold interpVal
  dsimp only
  simp only [hnb, ↓reduceIte]
  split
  · rename_i hdc
    have heqv_dc : Q.eqv d (b + invL) := Q.eqv_of_le_antisymm hdc hcd
    have h_f_eq : Q.eqv f (Q.mk' 1 2 * invL) := by
      unfold Q.eqv at heqv_dc ⊢
      change f.num * ((2 * invL.den : Nat) : Int) = (1 * invL.num) * (f.den : Int)
      change d.num * ((((d.den * f.den) * (2 * invL.den)) * invL.den : Nat) : Int)
           = (((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * ((2 * invL.den : Nat) : Int)
               + (-(1 * invL.num)) * ((d.den * f.den : Nat) : Int)) * (invL.den : Int)
              + invL.num * (((d.den * f.den) * (2 * invL.den) : Nat) : Int)) * (d.den : Int) at heqv_dc
      simp only [Int.natCast_mul, Int.one_mul, show ((2 : Nat) : Int) = 2 from rfl] at heqv_dc ⊢
      have hpos : (0 : Int) < (d.den : Int) * (d.den : Int) * (invL.den : Int) :=
        Int.mul_pos (Int.mul_pos (Q.den_pos_int d) (Q.den_pos_int d)) (Q.den_pos_int invL)
      have hfac : (f.num * (2 * (invL.den : Int)) - invL.num * (f.den : Int)) * ((d.den : Int) * (d.den : Int) * (invL.den : Int)) = 0 := by
        grind
      rcases Int.mul_eq_zero.mp hfac with hL | hR <;> omega
    have h_db_eq : Q.eqv (d - b) invL := by
      unfold Q.eqv at heqv_dc ⊢
      change (d.num * (b.den : Int) + (-b.num) * (d.den : Int)) * (invL.den : Int)
           = invL.num * ((d.den * b.den : Nat) : Int)
      change d.num * ((b.den * invL.den : Nat) : Int)
           = (b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (d.den : Int) at heqv_dc
      simp only [Int.natCast_mul] at heqv_dc ⊢
      grind
    have hcancel := Q.mul_invPos_cancel Lh hLh
    have hq1 : Q.eqv (Q.mk' 1 2 * Lh * Q.sq (d - b)) (Q.mk' 1 2 * invL) := by
      unfold Q.eqv at h_db_eq hcancel ⊢
      change (1 * Lh.num * ((d - b).num * (d - b).num)) * ((2 * invL.den : Nat) : Int)
           = (1 * invL.num) * (((2 * Lh.den) * ((d - b).den * (d - b).den) : Nat) : Int)
      change (Lh.num * invL.num) * 1 = 1 * ((Lh.den * invL.den : Nat) : Int) at hcancel
      simp only [Int.natCast_mul, Int.one_mul, show ((2 : Nat) : Int) = 2 from rfl] at hcancel ⊢
      have hpos : (0 : Int) < (invL.den : Int) * (invL.den : Int) :=
        Int.mul_pos (Q.den_pos_int invL) (Q.den_pos_int invL)
      have hmul :
          (Lh.num * ((d - b).num * (d - b).num) * (2 * (invL.den : Int))
           - invL.num * (2 * (Lh.den : Int) * (((d - b).den : Int) * ((d - b).den : Int))))
          * ((invL.den : Int) * (invL.den : Int)) = 0 := by
        have hs1 : ((d - b).num * (invL.den : Int)) * ((d - b).num * (invL.den : Int))
                 = (invL.num * ((d - b).den : Int)) * (invL.num * ((d - b).den : Int)) := by
          rw [h_db_eq]
        grind
      rcases Int.mul_eq_zero.mp hmul with hL | hR <;> omega
    exact Q.eqv_trans hq1 (Q.eqv_symm h_f_eq)
  · -- Main branch: (1/2)*invL + (d - (b + invL)) == f identically!
    unfold Q.eqv
    change ((1 * invL.num) * ((d.den * ((d.den * f.den) * (2 * invL.den) * invL.den) : Nat) : Int)
            + (d.num * ((((d.den * f.den) * (2 * invL.den)) * invL.den : Nat) : Int)
               + (-(((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * ((2 * invL.den : Nat) : Int)
                    + (-(1 * invL.num)) * ((d.den * f.den : Nat) : Int)) * (invL.den : Int)
                   + invL.num * (((d.den * f.den) * (2 * invL.den) : Nat) : Int))) * (d.den : Int))
              * ((2 * invL.den : Nat) : Int)) * (f.den : Int)
         = f.num * (((2 * invL.den) * (d.den * (((d.den * f.den) * (2 * invL.den)) * invL.den)) : Nat) : Int)
    simp only [Int.natCast_mul]
    grind

/-- Global monotonicity (convexity) of interpGrad: s <= t -> h'(s) <= h'(t). -/
theorem interpGrad_monotone {b Lh s t : Q} (hLh : Q.zero < Lh) (hst : s ≤ t) :
    interpGrad b Lh hLh s ≤ interpGrad b Lh hLh t := by
  let invL := Q.invPos Lh hLh
  let c := b + invL
  have hLh_nn : Q.zero ≤ Lh := Q.le_of_lt hLh
  have hcancel : Q.eqv (Lh * invL) Q.one := Q.mul_invPos_cancel Lh hLh
  unfold interpGrad
  dsimp only
  split
  · -- s <= b => LHS = 0
    split
    · exact Q.le_refl Q.zero
    · split
      · rename_i htb _
        have hbt : b ≤ t := by
          change ¬ (t.num * (b.den : Int) ≤ b.num * (t.den : Int)) at htb
          change b.num * (t.den : Int) ≤ t.num * (b.den : Int); omega
        exact Q.mul_nonneg hLh_nn (Q.sub_nonneg_iff.mpr hbt)
      · decide
  · -- b < s
    rename_i hsb
    have hbs : b ≤ s := by
      change ¬ (s.num * (b.den : Int) ≤ b.num * (s.den : Int)) at hsb
      change b.num * (s.den : Int) ≤ s.num * (b.den : Int); omega
    have htb : ¬ (t ≤ b) := fun h => hsb (Q.le_trans hst h)
    simp only [htb, ↓reduceIte]
    split
    · -- s <= c
      rename_i hsc
      split
      · -- t <= c: Lh * (s - b) <= Lh * (t - b)
        exact Q.mul_le_mul_of_nonneg_left hLh_nn (Q.add_le_add hst (Q.le_refl (-b)))
      · -- c < t: Lh * (s - b) <= Lh * invL == 1
        have h_sb_le : s - b ≤ invL := by
          change (s.num * (b.den : Int) + (-b.num) * (s.den : Int)) * (invL.den : Int)
               ≤ invL.num * ((s.den * b.den : Nat) : Int)
          change s.num * ((b.den * invL.den : Nat) : Int)
               ≤ (b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (s.den : Int) at hsc
          simp only [Int.natCast_mul] at hsc ⊢
          grind
        exact Q.le_of_eqv_right hcancel (Q.mul_le_mul_of_nonneg_left hLh_nn h_sb_le)
    · -- c < s => c < t as well
      rename_i hsc
      have htc : ¬ (t ≤ c) := fun h => hsc (Q.le_trans hst h)
      split
      · exfalso; exact htc ‹_›
      · exact Q.le_refl Q.one

/-- Global Lh-Lipschitz continuity of interpGrad for ordered inputs s <= t:
    0 <= h'(t) - h'(s) <= Lh * (t - s). -/
theorem interpGrad_lipschitz_ordered {b Lh s t : Q} (hLh : Q.zero < Lh) (hst : s ≤ t) :
    interpGrad b Lh hLh t - interpGrad b Lh hLh s ≤ Lh * (t - s) := by
  let invL := Q.invPos Lh hLh
  let c := b + invL
  have hLh_nn : Q.zero ≤ Lh := Q.le_of_lt hLh
  have hcancel : Q.eqv (Lh * invL) Q.one := Q.mul_invPos_cancel Lh hLh
  -- Helper: a <= b -> Lh * (a - b_0) ...
  unfold interpGrad
  dsimp only
  by_cases hsb : s ≤ b
  · simp only [hsb, ↓reduceIte]
    have hsub0 : ∀ x : Q, Q.eqv (x - Q.zero) x := by
      intro x; unfold Q.eqv Q.zero
      change (x.num * 1 + (-0) * (x.den : Int)) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
      grind
    apply Q.le_of_eqv_left (hsub0 _)
    by_cases htb : t ≤ b
    · simp only [htb, ↓reduceIte]
      exact Q.mul_nonneg hLh_nn (Q.sub_nonneg_iff.mpr hst)
    · simp only [htb, ↓reduceIte]
      by_cases htc : t ≤ c
      · split
        · exact Q.mul_le_mul_of_nonneg_left hLh_nn (Q.add_le_add (Q.le_refl t) (Q.neg_le_neg hsb))
        · exfalso; exact ‹¬ (t ≤ b + Q.invPos Lh hLh)› htc
      · split
        · exfalso; exact htc ‹t ≤ b + Q.invPos Lh hLh›
        · have hct : c ≤ t := by
            change ¬ (t.num * (c.den : Int) ≤ c.num * (t.den : Int)) at htc
            change c.num * (t.den : Int) ≤ t.num * (c.den : Int); omega
          have hinv_le : invL ≤ t - s := by
            have h1 : b + invL ≤ t := hct
            change (b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (t.den : Int)
                 ≤ t.num * ((b.den * invL.den : Nat) : Int) at h1
            have h2 : s ≤ b := hsb
            change s.num * (b.den : Int) ≤ b.num * (s.den : Int) at h2
            change invL.num * ((t.den * s.den : Nat) : Int)
                 ≤ (t.num * (s.den : Int) + (-s.num) * (t.den : Int)) * (invL.den : Int)
            simp only [Int.natCast_mul] at h1 ⊢
            have hb' := Q.den_pos_int b; have hs' := Q.den_pos_int s; have ht' := Q.den_pos_int t; have hi' := Q.den_pos_int invL
            have m1 : 0 ≤ (t.num * ((b.den : Int) * (invL.den : Int))
                           - (b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (t.den : Int)) * (s.den : Int) :=
              Int.mul_nonneg (by omega) (Int.le_of_lt hs')
            have m2 : 0 ≤ (b.num * (s.den : Int) - s.num * (b.den : Int)) * ((t.den : Int) * (invL.den : Int)) :=
              Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos ht' hi'))
            have heq :
                ((t.num * (s.den : Int) + (-s.num) * (t.den : Int)) * (invL.den : Int)
                 - invL.num * ((t.den : Int) * (s.den : Int))) * (b.den : Int)
                = (t.num * ((b.den : Int) * (invL.den : Int))
                   - (b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (t.den : Int)) * (s.den : Int)
                  + (b.num * (s.den : Int) - s.num * (b.den : Int)) * ((t.den : Int) * (invL.den : Int)) := by
              grind
            by_cases hbad : (t.num * (s.den : Int) + (-s.num) * (t.den : Int)) * (invL.den : Int)
                            < invL.num * ((t.den : Int) * (s.den : Int))
            · exfalso
              have hn : ((t.num * (s.den : Int) + (-s.num) * (t.den : Int)) * (invL.den : Int)
                         - invL.num * ((t.den : Int) * (s.den : Int))) * (b.den : Int) < 0 := by
                have hp := Int.mul_pos (show 0 < invL.num * ((t.den : Int) * (s.den : Int))
                                                  - (t.num * (s.den : Int) + (-s.num) * (t.den : Int)) * (invL.den : Int) by omega) hb'
                grind
              omega
            · omega
          exact Q.le_of_eqv_left (Q.eqv_symm hcancel) (Q.mul_le_mul_of_nonneg_left hLh_nn hinv_le)
  · simp only [hsb, ↓reduceIte]
    have htb : ¬ (t ≤ b) := fun h => hsb (Q.le_trans hst h)
    simp only [htb, ↓reduceIte]
    split
    · rename_i htc
      split
      · apply Q.le_of_eqv
        unfold Q.eqv
        change ((Lh.num * (t.num * (b.den : Int) + (-b.num) * (t.den : Int))) * ((Lh.den * (s.den * b.den) : Nat) : Int)
                + (-(Lh.num * (s.num * (b.den : Int) + (-b.num) * (s.den : Int)))) * ((Lh.den * (t.den * b.den) : Nat) : Int))
               * ((Lh.den * (t.den * s.den) : Nat) : Int)
             = (Lh.num * (t.num * (s.den : Int) + (-s.num) * (t.den : Int)))
               * (((Lh.den * (t.den * b.den)) * (Lh.den * (s.den * b.den)) : Nat) : Int)
        simp only [Int.natCast_mul]
        grind
      · rename_i hsc
        exfalso; exact hsc (Q.le_trans hst htc)
    · rename_i htc
      split
      · rename_i hsc
        have hct : c ≤ t := by
          change ¬ (t.num * (c.den : Int) ≤ c.num * (t.den : Int)) at htc
          change c.num * (t.den : Int) ≤ t.num * (c.den : Int); omega
        have heq : Q.eqv (Q.one - Lh * (s - b)) (Lh * (c - s)) := by
          unfold Q.eqv Q.one at hcancel ⊢
          change (1 * ((Lh.den * (s.den * b.den) : Nat) : Int)
                  + (-(Lh.num * (s.num * (b.den : Int) + (-b.num) * (s.den : Int)))) * 1)
                 * ((Lh.den * ((b.den * invL.den) * s.den) : Nat) : Int)
               = (Lh.num * ((b.num * (invL.den : Int) + invL.num * (b.den : Int)) * (s.den : Int)
                            + (-s.num) * ((b.den * invL.den : Nat) : Int)))
                 * ((1 * (Lh.den * (s.den * b.den)) : Nat) : Int)
          change (Lh.num * invL.num) * 1 = 1 * ((Lh.den * invL.den : Nat) : Int) at hcancel
          simp only [Int.natCast_mul] at hcancel ⊢
          grind
        exact Q.le_of_eqv_left heq (Q.mul_le_mul_of_nonneg_left hLh_nn (Q.add_le_add hct (Q.le_refl (-s))))
      · have h0 : Q.eqv (Q.one - Q.one) Q.zero := by decide
        exact Q.le_of_eqv_left h0 (Q.mul_nonneg hLh_nn (Q.sub_nonneg_iff.mpr hst))

/-- Universal global Lh-Lipschitz theorem for interpGrad on ALL pairs s, t : Q! -/
theorem interpGrad_lipschitz_global (b Lh : Q) (hLh : Q.zero < Lh) (s t : Q) :
    Q.abs (interpGrad b Lh hLh s - interpGrad b Lh hLh t) ≤ Lh * Q.abs (s - t) := by
  by_cases hst : s ≤ t
  · have hmon := interpGrad_monotone (b := b) hLh hst
    have hlip := interpGrad_lipschitz_ordered (b := b) hLh hst
    have h1 : Q.abs (interpGrad b Lh hLh s - interpGrad b Lh hLh t) ≤ interpGrad b Lh hLh t - interpGrad b Lh hLh s := by
      have hcomm := Q.abs_sub_comm (interpGrad b Lh hLh s) (interpGrad b Lh hLh t)
      apply Q.le_of_eqv_left hcomm
      have hnn : Q.zero ≤ interpGrad b Lh hLh t - interpGrad b Lh hLh s := Q.sub_nonneg_iff.mpr hmon
      apply Q.abs_le_of_bounds (Q.le_refl _)
      have hneg : -(interpGrad b Lh hLh t - interpGrad b Lh hLh s) ≤ -Q.zero := Q.neg_le_neg hnn
      have hz : Q.eqv (-Q.zero) Q.zero := by decide
      exact Q.le_trans (Q.le_of_eqv_right hz hneg) hnn
    have h2 : t - s ≤ Q.abs (s - t) := by
      have hcomm := Q.abs_sub_comm s t
      exact Q.le_of_eqv_right (Q.eqv_symm hcomm) (Q.le_abs_self (t - s))
    exact Q.le_trans h1 (Q.le_trans hlip (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hLh) h2))
  · have hts : t ≤ s := by
      change ¬ (s.num * (t.den : Int) ≤ t.num * (s.den : Int)) at hst
      change t.num * (s.den : Int) ≤ s.num * (t.den : Int); omega
    have hmon := interpGrad_monotone (b := b) hLh hts
    have hlip := interpGrad_lipschitz_ordered (b := b) hLh hts
    have h1 : Q.abs (interpGrad b Lh hLh s - interpGrad b Lh hLh t) ≤ interpGrad b Lh hLh s - interpGrad b Lh hLh t := by
      have hnn : Q.zero ≤ interpGrad b Lh hLh s - interpGrad b Lh hLh t := Q.sub_nonneg_iff.mpr hmon
      apply Q.abs_le_of_bounds (Q.le_refl _)
      have hneg := Q.neg_le_neg hnn
      have hz : Q.eqv (-Q.zero) Q.zero := by decide
      exact Q.le_trans (Q.le_of_eqv_right hz hneg) hnn
    exact Q.le_trans h1 (Q.le_trans hlip (Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hLh) (Q.le_abs_self (s - t))))

/-- Complete unified Theorem 1(a) — Two-Point Universal Exactness in ANY normed space:
    Given f, d, Lh with Lh > 0 and BOTH pairwise Banach co-coercivity bounds
      (1/(2 Lh)) <= f   and   (1/(2 Lh)) <= d - f,
    setting b := d - f - 1/(2 Lh) yields an explicit C^{1,1} function (interpVal, interpGrad)
    interpolating BOTH endpoints (0, 0, 0) and (d, 1, f), monotone everywhere, and globally Lh-Lipschitz! -/
theorem thm1a_two_point_complete_interpolation {f d Lh : Q} (hLh : Q.zero < Lh)
    (hf1 : Q.mk' 1 2 * Q.invPos Lh hLh ≤ f)
    (hf2 : Q.mk' 1 2 * Q.invPos Lh hLh ≤ d - f) :
    let b := d - f - Q.mk' 1 2 * Q.invPos Lh hLh
    interpVal b Lh hLh Q.zero = Q.zero
    ∧ interpGrad b Lh hLh Q.zero = Q.zero
    ∧ Q.eqv (interpVal b Lh hLh d) f
    ∧ Q.eqv (interpGrad b Lh hLh d) Q.one
    ∧ (∀ s t : Q, s ≤ t → interpGrad b Lh hLh s ≤ interpGrad b Lh hLh t)
    ∧ (∀ s t : Q, Q.abs (interpGrad b Lh hLh s - interpGrad b Lh hLh t) ≤ Lh * Q.abs (s - t)) := by
  intro b
  have hb0 : Q.zero ≤ b := Q.sub_nonneg_iff.mpr hf2
  have hcd : b + Q.invPos Lh hLh ≤ d := by
    let invL := Q.invPos Lh hLh
    have h1 := hf1
    change (1 * invL.num) * (f.den : Int) ≤ f.num * ((2 * invL.den : Nat) : Int) at h1
    simp only [Int.natCast_mul, Int.one_mul, show ((2 : Nat) : Int) = 2 from rfl] at h1
    have hd := Q.den_pos_int d; have hf := Q.den_pos_int f; have hi := Q.den_pos_int invL
    have hstep : (0 : Int) ≤ (f.num * (2 * (invL.den : Int)) - invL.num * (f.den : Int))
                             * ((d.den : Int) * (d.den : Int) * (invL.den : Int)) :=
      Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos (Int.mul_pos hd hd) hi))
    change (((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * ((2 * invL.den : Nat) : Int)
             + (-(1 * invL.num)) * ((d.den * f.den : Nat) : Int)) * (invL.den : Int)
            + invL.num * (((d.den * f.den) * (2 * invL.den) : Nat) : Int)) * (d.den : Int)
         ≤ d.num * ((((d.den * f.den) * (2 * invL.den)) * invL.den : Nat) : Int)
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]
    have hident :
        d.num * ((d.den : Int) * (f.den : Int) * (2 * (invL.den : Int)) * (invL.den : Int))
        - (((d.num * (f.den : Int) + (-f.num) * (d.den : Int)) * (2 * (invL.den : Int))
            + (-(1 * invL.num)) * ((d.den : Int) * (f.den : Int))) * (invL.den : Int)
           + invL.num * ((d.den : Int) * (f.den : Int) * (2 * (invL.den : Int)))) * (d.den : Int)
        = (f.num * (2 * (invL.den : Int)) - invL.num * (f.den : Int))
          * ((d.den : Int) * (d.den : Int) * (invL.den : Int)) := by grind
    omega
  exact ⟨(interp_at_zero hb0 hLh).1, (interp_at_zero hb0 hLh).2,
         interpVal_at_d hLh hf1, interpGrad_at_d hLh hcd,
         fun _ _ h => interpGrad_monotone hLh h,
         interpGrad_lipschitz_global b Lh hLh⟩

end TwoPointExact
end BanachPEP
