module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The least-residue carry cocycle

The integer definition is the boundary of the least-residue edge lift divided
by the modulus. Its indicator formula is proved, rather than used as a definition.
-/

@[expose] public section
namespace AsymptoticSierksma

/-- Integral boundary of the least-residue edge lift. -/
def carryNumerator (p : ℕ) (u x y : ZMod p) : ℤ :=
  ((u-x).val : ℤ) + ((x-y).val : ℤ) - ((u-y).val : ℤ)

/-- The actual integral carry, with the manuscript's orientation. -/
def carryInt (p : ℕ) (u x y : ZMod p) : ℤ :=
  carryNumerator p u x y / (p : ℤ)

/-- The carry cochain with coefficients in the prime residue field. -/
def carry (p : ℕ) (u x y : ZMod p) : ZMod p :=
  carryInt p u x y

/-- The boundary is zero or exactly one modulus, according to the residue order. -/
theorem carryNumerator_eq (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carryNumerator p u x y = if (u-y).val < (u-x).val then (p : ℤ) else 0 := by
  have hab : (u-x)+(x-y)=u-y := by ring
  have hb := ZMod.val_lt (x-y)
  by_cases h : (u-x).val + (x-y).val < p
  · have hc := ZMod.val_add_of_lt h
    rw [hab] at hc
    have hn : ¬ (u-y).val < (u-x).val := by omega
    rw [ite_eq_right hn]
    dsimp [carryNumerator]
    omega
  · have hc := ZMod.val_add_val_of_le (a:=u-x) (b:=x-y) (by omega)
    rw [hab] at hc
    have hy : (u-y).val < (u-x).val := by omega
    rw [ite_eq_left hy]
    dsimp [carryNumerator]
    omega

/-- The least-lift quotient is the winding indicator, including repeated colors. -/
theorem carryInt_eq_indicator (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carryInt p u x y = if (u-y).val < (u-x).val then 1 else 0 := by
  rw [carryInt, carryNumerator_eq]
  split_ifs <;> simp [NeZero.ne p]

theorem carry_eq_indicator (p : ℕ) [NeZero p] (u x y : ZMod p) :
    carry p u x y = if (u-y).val < (u-x).val then 1 else 0 := by
  simp only [carry, carryInt_eq_indicator, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Exact divisibility of the lifted boundary. -/
theorem modulus_mul_carryInt (p : ℕ) [NeZero p] (u x y : ZMod p) :
    (p : ℤ) * carryInt p u x y = carryNumerator p u x y := by
  rw [carryInt_eq_indicator, carryNumerator_eq]
  split_ifs <;> simp

@[simp]
theorem carryInt_translate (p : ℕ) (u x y t : ZMod p) :
    carryInt p (u+t) (x+t) (y+t) = carryInt p u x y := by
  simp only [carryInt, carryNumerator, add_sub_add_right_eq_sub]

@[simp]
theorem carry_translate (p : ℕ) (u x y t : ZMod p) :
    carry p (u+t) (x+t) (y+t) = carry p u x y := by
  simp only [carry, carryInt_translate]

@[simp]
theorem carryInt_repeat_left (p : ℕ) (u y : ZMod p) : carryInt p u u y = 0 := by
  simp [carryInt, carryNumerator]

@[simp]
theorem carryInt_repeat_right (p : ℕ) (u x : ZMod p) : carryInt p u x x = 0 := by
  simp [carryInt, carryNumerator]

@[simp]
theorem carry_repeat_left (p : ℕ) (u y : ZMod p) : carry p u u y = 0 := by
  simp [carry]

@[simp]
theorem carry_repeat_right (p : ℕ) (u x : ZMod p) : carry p u x x = 0 := by
  simp [carry]

/-- The integer carry satisfies the actual ordered degree-two cocycle equation. -/
theorem carryInt_cocycle (p : ℕ) [NeZero p] (u x y z : ZMod p) :
    carryInt p x y z - carryInt p u y z + carryInt p u x z - carryInt p u x y = 0 := by
  have h : (p : ℤ) *
      (carryInt p x y z - carryInt p u y z + carryInt p u x z - carryInt p u x y) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_carryInt, carryNumerator]
    ring
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne p)

/-- The finite-field carry is an invariant normalized degree-two cocycle. -/
theorem carry_cocycle (p : ℕ) [NeZero p] (u x y z : ZMod p) :
    carry p x y z - carry p u y z + carry p u x z - carry p u x y = 0 := by
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_cocycle p u x y z)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_zero, carry] using h

/-- Reversal relative to the cut at minus one reverses ordinary residue order. -/
theorem val_neg_one_sub (p : ℕ) [NeZero p] (x : ZMod p) :
    (-1-x).val = p-1-x.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [ZMod.val_sub (by simpa only [ZMod.val_neg_one] using Nat.le_of_lt_succ (ZMod.val_lt x))]
    simp only [ZMod.val_neg_one, Nat.add_sub_cancel]

/-- At the cut preceding zero the carry is precisely the increasing-pair indicator. -/
theorem carry_neg_one (p : ℕ) [NeZero p] (x y : ZMod p) :
    carry p (-1) x y = if x.val < y.val then 1 else 0 := by
  rw [carry_eq_indicator, val_neg_one_sub, val_neg_one_sub]
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have he : p-1-y.val < p-1-x.val ↔ x.val < y.val := by omega
  simp only [he]

end AsymptoticSierksma
