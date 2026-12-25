/-
  BanachPEP/RatArith.lean
  Minimal pure-kernel exact rational arithmetic over Q (zero Mathlib, zero sorry,
  zero native_decide). Operations preserve raw cross-multiplication semantics
  definitionally so universal algebraic identities reduce directly to Int.
-/

namespace BanachPEP

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one : Q := ⟨1, 1, Nat.zero_lt_one⟩
def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mk' (n : Int) (d : Nat) (h : 0 < d := by omega) : Q := ⟨n, d, h⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : Q) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def max (a b : Q) : Q := if le a b then b else a

def min (a b : Q) : Q := if le a b then a else b

def sq (a : Q) : Q := mul a a

def invPos (a : Q) (ha : lt zero a) : Q :=
  have hnum : 0 < a.num := by
    unfold lt zero at ha
    change (0 : Int) * (a.den : Int) < a.num * (1 : Int) at ha
    omega
  ⟨(a.den : Int), a.num.toNat, by omega⟩

def divPos (a b : Q) (hb : lt zero b) : Q := mul a (invPos b hb)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩
instance {n : Nat} : OfNat Q n := ⟨ofNat n⟩
instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

private theorem mul_le_mul_of_pos_right {x y z : Int} (h : x ≤ y) (hz : 0 < z) : x * z ≤ y * z :=
  Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz)

private theorem le_of_mul_le_mul_pos_right {x y z : Int} (h : x * z ≤ y * z) (hz : 0 < z) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have h1 : (0 : Int) < x - y := by omega
    have h2 : (0 : Int) < (x - y) * z := Int.mul_pos h1 hz
    have h3 : (x - y) * z = x * z - y * z := Int.sub_mul x y z
    omega

private theorem eq_of_mul_eq_mul_pos_right {x y z : Int} (h : x * z = y * z) (hz : 0 < z) : x = y := by
  have h1 : x ≤ y := le_of_mul_le_mul_pos_right (Int.le_of_eq h) hz
  have h2 : y ≤ x := le_of_mul_le_mul_pos_right (Int.le_of_eq h.symm) hz
  omega

theorem eqv_refl (a : Q) : eqv a a := rfl

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb := den_pos_int b
  apply eq_of_mul_eq_mul_pos_right _ hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha := den_pos_int a
  have hb := den_pos_int b
  have hc := den_pos_int c
  apply le_of_mul_le_mul_pos_right _ hb
  have s1 := mul_le_mul_of_pos_right h1 hc
  have s2 := mul_le_mul_of_pos_right h2 ha
  have e1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
  omega

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) < c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_pos_int a
  have hb := den_pos_int b
  have hc := den_pos_int c
  have s1 := mul_le_mul_of_pos_right h1 hc
  have h2' : 0 < (c.num * (b.den : Int) - b.num * (c.den : Int)) * (a.den : Int) :=
    Int.mul_pos (by omega) ha
  have h2'' : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) := by
    have : (c.num * (b.den : Int) - b.num * (c.den : Int)) * (a.den : Int) =
        (c.num * (b.den : Int)) * (a.den : Int) - (b.num * (c.den : Int)) * (a.den : Int) := Int.sub_mul _ _ _
    omega
  have e1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
  have hstrict : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  by_cases hle : c.num * (a.den : Int) ≤ a.num * (c.den : Int)
  · exfalso
    have := mul_le_mul_of_pos_right hle hb
    omega
  · omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem not_lt_of_le {a b : Q} (h : a ≤ b) : ¬ (b < a) := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change ¬ (b.num * (a.den : Int) < a.num * (b.den : Int))
  omega

theorem le_of_eqv {a b : Q} (h : eqv a b) : a ≤ b := Int.le_of_eq h

theorem le_of_eqv_left {a a' b : Q} (he : eqv a a') (h : a' ≤ b) : a ≤ b :=
  le_trans (le_of_eqv he) h

theorem le_of_eqv_right {a b b' : Q} (he : eqv b b') (h : a ≤ b) : a ≤ b' :=
  le_trans h (le_of_eqv he)

theorem eqv_of_le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : eqv a b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (a.den : Int) ≤ a.num * (b.den : Int) at h2
  unfold eqv; omega

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)
      ≤ (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have ha := den_pos_int a; have hb := den_pos_int b
  have hc := den_pos_int c; have hd := den_pos_int d
  have s1 := mul_le_mul_of_pos_right h1 (Int.mul_pos hc hd)
  have s2 := mul_le_mul_of_pos_right h2 (Int.mul_pos ha hb)
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int))
          = (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int))
            + (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
          = (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int))
            + (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem mul_le_mul_of_nonneg_left {c a b : Q} (hc : zero ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  change (0 : Int) * (c.den : Int) ≤ c.num * (1 : Int) at hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int)
      ≤ (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcn : 0 ≤ c.num := by omega
  have hcd := den_pos_int c
  have s := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hcn (Int.le_of_lt hcd))
  have hL : c.num * a.num * ((c.den : Int) * (b.den : Int))
          = (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by grind
  have hR : c.num * b.num * ((c.den : Int) * (a.den : Int))
          = (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by grind
  omega

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : zero ≤ c) : a * c ≤ b * c := by
  have hc1 := mul_le_mul_of_nonneg_left hc h
  have e1 : eqv (a * c) (c * a) := by
    unfold eqv; change (a.num * c.num) * ((c.den * a.den : Nat) : Int) = (c.num * a.num) * ((a.den * c.den : Nat) : Int)
    rw [Int.mul_comm a.num c.num, Nat.mul_comm c.den a.den]
  have e2 : eqv (c * b) (b * c) := by
    unfold eqv; change (c.num * b.num) * ((b.den * c.den : Nat) : Int) = (b.num * c.num) * ((c.den * b.den : Nat) : Int)
    rw [Int.mul_comm c.num b.num, Nat.mul_comm b.den c.den]
  exact le_trans (le_of_eqv e1) (le_trans hc1 (le_of_eqv e2))

theorem sub_nonneg_iff {a b : Q} : zero ≤ b - a ↔ a ≤ b := by
  change (0 : Int) * ((b.den * a.den : Nat) : Int) ≤ (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * (1 : Int)
      ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have hneg : (-a.num) * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul a.num (b.den : Int)
  omega

theorem sq_nonneg (a : Q) : zero ≤ sq a := by
  change (0 : Int) * ((a.den * a.den : Nat) : Int) ≤ (a.num * a.num) * (1 : Int)
  have : 0 ≤ a.num * a.num := by
    rcases Int.le_total 0 a.num with h | h
    · exact Int.mul_nonneg h h
    · have hp : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at hp; exact hp
  omega

theorem abs_nonneg (a : Q) : zero ≤ abs a := by
  change (0 : Int) * (a.den : Int) ≤ (a.num.natAbs : Int) * (1 : Int)
  omega

theorem le_abs_self (a : Q) : a ≤ abs a := by
  change a.num * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  exact mul_le_mul_of_pos_right (by omega) (den_pos_int a)

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  change (-a.num) * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  exact mul_le_mul_of_pos_right (by omega) (den_pos_int a)

theorem abs_le_of_bounds {a b : Q} (h1 : a ≤ b) (h2 : -a ≤ b) : abs a ≤ b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change (-a.num) * (b.den : Int) ≤ b.num * (a.den : Int) at h2
  change (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int)
  by_cases hsign : 0 ≤ a.num
  · have : (a.num.natAbs : Int) = a.num := by omega
    rw [this]; exact h1
  · have : (a.num.natAbs : Int) = -a.num := by omega
    rw [this]; exact h2

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le_of_bounds
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · have hsum := add_le_add (neg_le_abs_self a) (neg_le_abs_self b)
    have heq : eqv (-(a + b)) (-a + -b) := by
      unfold eqv
      change (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int)
           = ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
      grind
    exact le_of_eqv_left heq hsum

theorem le_max_left (a b : Q) : a ≤ max a b := by
  unfold max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ max a b := by
  unfold max; split
  · exact le_refl b
  · rename_i h
    change ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) at h
    change b.num * (a.den : Int) ≤ a.num * (b.den : Int)
    omega

theorem max_le {a b c : Q} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  unfold max; split
  · exact h2
  · exact h1

theorem mul_nonneg {a b : Q} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a * b := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) at ha
  change (0 : Int) * (b.den : Int) ≤ b.num * (1 : Int) at hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Int)
  have h3 : 0 ≤ a.num * b.num := Int.mul_nonneg (by omega) (by omega)
  omega

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  have e1 : (-b.num) * (a.den : Int) = -(b.num * (a.den : Int)) := Int.neg_mul _ _
  have e2 : (-a.num) * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul _ _
  omega

theorem abs_sub_comm (a b : Q) : eqv (abs (a - b)) (abs (b - a)) := by
  unfold eqv
  change ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)).natAbs : Int) * ((b.den * a.den : Nat) : Int)
       = ((b.num * (a.den : Int) + (-a.num) * (b.den : Int)).natAbs : Int) * ((a.den * b.den : Nat) : Int)
  have e1 : (-b.num) * (a.den : Int) = -(b.num * (a.den : Int)) := Int.neg_mul _ _
  have e2 : (-a.num) * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul _ _
  have hnat : ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)).natAbs : Int)
            = ((b.num * (a.den : Int) + (-a.num) * (b.den : Int)).natAbs : Int) := by omega
  rw [hnat, Nat.mul_comm]

theorem mul_invPos_cancel (a : Q) (ha : lt zero a) : eqv (a * invPos a ha) one := by
  unfold eqv invPos one
  change (a.num * (a.den : Int)) * (1 : Int) = (1 : Int) * ((a.den * a.num.toNat : Nat) : Int)
  have hnum : 0 < a.num := by
    unfold lt zero at ha
    change (0 : Int) * (a.den : Int) < a.num * (1 : Int) at ha
    omega
  rw [Int.natCast_mul]
  have hto : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hnum)
  rw [hto]; grind

theorem add_eqv_congr {a a' b b' : Q} (h1 : eqv a a') (h2 : eqv b b') : eqv (a + b) (a' + b') := by
  unfold eqv at h1 h2 ⊢
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den * b'.den : Nat) : Int)
       = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]; grind

theorem abs_eqv_congr {a b : Q} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv at h ⊢
  change (a.num.natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (a.den : Int)
  have ha := den_pos_int a; have hb := den_pos_int b
  by_cases h1 : 0 ≤ a.num <;> by_cases h2 : 0 ≤ b.num
  · have e1 : (a.num.natAbs : Int) = a.num := by omega
    have e2 : (b.num.natAbs : Int) = b.num := by omega
    rw [e1, e2]; exact h
  · exfalso
    have hp : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg h1 (Int.le_of_lt hb)
    have hn : 0 < (-b.num) * (a.den : Int) := Int.mul_pos (by omega) ha
    have he : (-b.num) * (a.den : Int) = -(b.num * (a.den : Int)) := Int.neg_mul _ _
    omega
  · exfalso
    have hp : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg h2 (Int.le_of_lt ha)
    have hn : 0 < (-a.num) * (b.den : Int) := Int.mul_pos (by omega) hb
    have he : (-a.num) * (b.den : Int) = -(a.num * (b.den : Int)) := Int.neg_mul _ _
    omega
  · have e1 : (a.num.natAbs : Int) = -a.num := by omega
    have e2 : (b.num.natAbs : Int) = -b.num := by omega
    rw [e1, e2]; grind

theorem eqv_zero_num {a : Q} (h : eqv a zero) : a.num = 0 := by
  unfold eqv zero at h
  change a.num * 1 = 0 * (a.den : Int) at h
  omega

end Q
end BanachPEP
