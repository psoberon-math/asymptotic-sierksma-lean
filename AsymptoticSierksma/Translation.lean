module
public import AsymptoticSierksma.Pairing
public import Mathlib.Algebra.CharP.LinearMaps
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Simultaneous translation, as a linear endomorphism of the bounded polynomial box. -/
def translateLinear (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    Module.End (ZMod p) (PolyBox p) where
  toFun := translateBox p c
  map_add' P Q := by
    apply evalBox_injective p
    funext x y
    simp only [eval_translateBox, evalBox_add]
  map_smul' c P := by
    apply evalBox_injective p
    funext x y
    simp only [eval_translateBox, evalBox_smul, RingHom.id_apply]

@[simp] theorem translateLinear_apply (p : ℕ) [Fact p.Prime]
    (c : ZMod p) (P : PolyBox p) :
    translateLinear p c P = translateBox p c P := rfl

@[simp] theorem translateBox_zero (p : ℕ) [Fact p.Prime] (P : PolyBox p) :
    translateBox p 0 P = P := by
  apply evalBox_injective p
  funext x y
  simp [eval_translateBox]

theorem translateBox_add (p : ℕ) [Fact p.Prime] (c d : ZMod p) (P : PolyBox p) :
    translateBox p c (translateBox p d P) = translateBox p (c+d) P := by
  apply evalBox_injective p
  funext x y
  simp [eval_translateBox, add_assoc]

@[simp] theorem translateLinear_zero (p : ℕ) [Fact p.Prime] :
    translateLinear p 0 = 1 := by
  ext P i
  simp

theorem translateLinear_add (p : ℕ) [Fact p.Prime] (c d : ZMod p) :
    translateLinear p (c+d) = translateLinear p c * translateLinear p d := by
  ext P i
  simp [Module.End.mul_apply, translateBox_add]

theorem translateLinear_one_pow (p n : ℕ) [Fact p.Prime] :
    (translateLinear p 1)^n = translateLinear p (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, translateLinear_add]

@[simp] theorem translateLinear_one_pow_prime (p : ℕ) [Fact p.Prime] :
    (translateLinear p 1)^p = 1 := by
  simp [translateLinear_one_pow]

/-- The difference operator of simultaneous cyclic translation is nilpotent. -/
theorem translation_difference_pow (p : ℕ) [Fact p.Prime] :
    (translateLinear p 1 - 1)^p = 0 := by
  by_cases ha : (p - 1) / 2 = 0
  · ext P i
    exact Fin.elim0 (ha ▸ i.1)
  let : NeZero ((p - 1) / 2) := ⟨ha⟩
  let : CharP (Module.End (ZMod p) (PolyBox p)) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (Module.End (ZMod p) (PolyBox p))).injective p
  rw [sub_pow_char_of_commute p (Commute.one_right _)]
  simp

/-- Invariance under the unit translation gives invariance under every field translation. -/
theorem translateBox_eq_self_of_one (p : ℕ) [Fact p.Prime] (P : PolyBox p)
    (hP : translateBox p 1 P = P) (c : ZMod p) :
    translateBox p c P = P := by
  have hn (n : ℕ) : ((translateLinear p 1)^n) P = P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      exact hP
  simpa [translateLinear_one_pow] using hn c.val

/-- A fixed polynomial is a polynomial in the difference on the evaluation grid. -/
theorem evalBox_fixed_difference (p : ℕ) [Fact p.Prime] (P : PolyBox p)
    (hP : translateBox p 1 P = P) (x y : ZMod p) :
    evalBox p P x y = evalBox p P (x-y) 0 := by
  have h := congrArg (fun Q => evalBox p Q x y)
    (translateBox_eq_self_of_one p P hP (-y))
  simpa [eval_translateBox, sub_eq_add_neg] using h.symm

end AsymptoticSierksma
