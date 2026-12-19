module
public import AsymptoticSierksma.WordTensor
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic

/-!
# The alternating sign root at two colors

The sign edge cochain detects different endpoint colors. Its ordered cup
power selects exactly one rooted alternating word, whose actual color tensor
is nonzero, detected by a linear functional on the tensor quotient.
-/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The mod-two sign edge cochain. -/
def signEdge (u x : ZMod 2) : ZMod 2 := if u = x then 0 else 1

/-- The sign edge is precisely the mod-two color difference. -/
theorem signEdge_eq_sub (u x : ZMod 2) : signEdge u x = u-x := by
  fin_cases u <;> fin_cases x <;> decide

@[simp]
theorem signEdge_translate (u x t : ZMod 2) : signEdge (u+t) (x+t) = signEdge u x := by
  simp only [signEdge_eq_sub, add_sub_add_right_eq_sub]

theorem signEdge_cocycle (u x y : ZMod 2) :
    signEdge x y - signEdge u y + signEdge u x = 0 := by
  simp only [signEdge_eq_sub]
  ring

theorem signEdge_eq_flip (u x : ZMod 2) : signEdge u x = if x=u+1 then 1 else 0 := by
  fin_cases u <;> fin_cases x <;> decide

/-- The unique alternating nonroot word after a fixed initial color. -/
def alternatingWord : (b : ℕ) → ZMod 2 → Fin b → ZMod 2
  | 0, _ => Fin.elim0
  | b+1, u => Fin.cons (u+1) (alternatingWord b (u+1))

/-- The ordered cup coefficient of consecutive sign edges. -/
def rootedSignProduct : (b : ℕ) → ZMod 2 → (Fin b → ZMod 2) → ZMod 2
  | 0, _, _ => 1
  | b+1, u, w => signEdge u (w 0) * rootedSignProduct b (w 0) (fun i => w i.succ)

/-- The sign cup power has exactly one rooted supporting word. -/
theorem rootedSignProduct_eq_indicator (b : ℕ) (u : ZMod 2) (w : Fin b → ZMod 2) :
    rootedSignProduct b u w = if w=alternatingWord b u then 1 else 0 := by
  induction b generalizing u with
  | zero => simp [rootedSignProduct, alternatingWord, Subsingleton.elim w Fin.elim0]
  | succ b ih =>
    rw [rootedSignProduct, ih, signEdge_eq_flip]
    by_cases h : w 0 = u+1
    · rw [ite_eq_left h, one_mul, h]
      have he : (fun i => w i.succ) = alternatingWord b (u+1) ↔
          w = alternatingWord (b+1) u := by
        constructor
        · intro ht
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun ht i
        · intro hw
          funext i
          exact congrFun hw i.succ
      simp only [he]
    · rw [ite_eq_right h, zero_mul, ite_eq_right]
      intro hw
      exact h (congrFun hw 0)

/-- The actual sign edge product on an ordered simplex. -/
def signCupCoefficient (b : ℕ) (c : Fin (b+1) → ZMod 2) : ZMod 2 :=
  ∏ i : Fin b, signEdge (c i.castSucc) (c i.succ)

theorem signCupCoefficient_eq_rooted (b : ℕ) (c : Fin (b+1) → ZMod 2) :
    signCupCoefficient b c = rootedSignProduct b (c 0) (fun i => c i.succ) := by
  induction b with
  | zero => simp [signCupCoefficient, rootedSignProduct]
  | succ b ih =>
    unfold signCupCoefficient
    rw [Fin.prod_univ_succ, rootedSignProduct]
    congr 1
    exact ih (fun i => c i.succ)

/-- The rooted sum of sign cup coefficients selects the alternating word
in any additive target with scalar multiplication. -/
theorem rootedSignProduct_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (b : ℕ) (u : ZMod 2) (f : (Fin b → ZMod 2) → M) :
    (∑ w, rootedSignProduct b u w • f w) = f (alternatingWord b u) := by
  simp only [rootedSignProduct_eq_indicator, ite_smul, one_smul, zero_smul]
  simp

/-- Summing coefficients defines a functional on the one-factor quotient
because the sum of the two color values is zero in characteristic two. -/
def binaryColorTotal : ColorQuotient (ZMod 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (Submodule.span (ZMod 2) {allColors (ZMod 2) (ZMod 2)}).liftQ
    (Finsupp.linearCombination (ZMod 2) (fun _ : ZMod 2 => (1 : ZMod 2))) (by
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change Finsupp.linearCombination (ZMod 2) (fun _ : ZMod 2 => (1 : ZMod 2))
        (allColors (ZMod 2) (ZMod 2)) = 0
      simp [allColors]
      decide)

@[simp]
theorem binaryColorTotal_colorClass (x : ZMod 2) :
    binaryColorTotal (colorClass (ZMod 2) (ZMod 2) x) = 1 := by
  simp [binaryColorTotal, colorClass]

/-- A tensor functional sending every binary word to one. -/
def binaryTensorTotal (I : Type*) [Fintype I] : ColorTensor (ZMod 2) I (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2)).compLinearMap (fun _ => binaryColorTotal))

@[simp]
theorem binaryTensorTotal_wordTensor (I : Type*) [Fintype I] (w : I → ZMod 2) :
    binaryTensorTotal I (wordTensor (ZMod 2) I (ZMod 2) w) = 1 := by
  simp [binaryTensorTotal, wordTensor, MultilinearMap.mkPiAlgebra_apply]

/-- Every literal binary word tensor is nonzero. -/
theorem binary_wordTensor_ne_zero (I : Type*) [Fintype I] (w : I → ZMod 2) :
    wordTensor (ZMod 2) I (ZMod 2) w ≠ 0 := by
  intro h
  have hx := binaryTensorTotal_wordTensor I w
  rw [h, map_zero] at hx
  exact zero_ne_one hx

/-- The rooted sign cup power is the nonzero alternating tensor. -/
theorem signCupCoefficient_root_nonzero (b : ℕ) (u : ZMod 2) :
    (∑ w : Fin b → ZMod 2, signCupCoefficient b (Fin.cons u w) •
      wordTensor (ZMod 2) (Fin b) (ZMod 2) w) ≠ 0 := by
  letI : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  simp_rw [signCupCoefficient_eq_rooted, Fin.cons_zero, Fin.cons_succ]
  rw [rootedSignProduct_sum]
  exact binary_wordTensor_ne_zero _ _

end AsymptoticSierksma
