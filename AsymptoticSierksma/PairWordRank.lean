module

public import AsymptoticSierksma.Definitions
public import AsymptoticSierksma.TensorCompression
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Rank of the actual weighted evaluation words

The form assigned to a pair `(x,y)` is exactly
`(x-y+1) P(x,y) Q(x,y)`. It has rank at most one, and this remains
true under identification by the reference form and common compression.
Tensor products of such words also retain rank at most one.
-/

@[expose] public section
open scoped BigOperators TensorProduct

namespace AsymptoticSierksma

/-- Evaluation of the bounded polynomial box as a linear functional. -/
def evalBoxLinear (p : ℕ) (x y : ZMod p) : PolyBox p →ₗ[ZMod p] ZMod p where
  toFun P := evalBox p P x y
  map_add' P Q := by simp [evalBox, add_mul, Finset.sum_add_distrib]
  map_smul' c P := by simp [evalBox, Finset.mul_sum, mul_assoc]

/-- The individual pair form used by Appendix A, before normalization. -/
def pairWordForm (p : ℕ) (x y : ZMod p) :
    PolyBox p →ₗ[ZMod p] (PolyBox p →ₗ[ZMod p] ZMod p) :=
  (evalBoxLinear p x y).smulRight ((x - y + 1) • evalBoxLinear p x y)

/-- This is precisely the manuscript's weight, without a change of pairing. -/
theorem pairWordForm_apply (p : ℕ) (x y : ZMod p) (P Q : PolyBox p) :
    pairWordForm p x y P Q = (x - y + 1) * evalBox p P x y * evalBox p Q x y := by
  simp [pairWordForm, evalBoxLinear, mul_left_comm, mul_comm]

/-- Every actual pair word has rank at most one. -/
theorem pairWordForm_rank_le_one (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    Module.finrank (ZMod p) (LinearMap.range (pairWordForm p x y)) ≤ 1 :=
  finrank_range_smulRight_le_one _ _

/-- Identification by any linear map from the dual retains the rank-one form. -/
theorem normalized_pairWordForm (p : ℕ) [Fact p.Prime] (x y : ZMod p)
    (j : (PolyBox p →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] PolyBox p) :
    j.comp (pairWordForm p x y) =
      (evalBoxLinear p x y).smulRight (j ((x - y + 1) • evalBoxLinear p x y)) := by
  ext P
  simp [pairWordForm]

/-- After normalization and common compression, each actual pair word still has rank ≤ 1. -/
theorem compressed_pairWordForm_rank_le_one {C : Type*} (p : ℕ) [Fact p.Prime]
    [AddCommGroup C] [Module (ZMod p) C] (x y : ZMod p)
    (j : (PolyBox p →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] PolyBox p)
    (π : PolyBox p →ₗ[ZMod p] C) (ι : C →ₗ[ZMod p] PolyBox p) :
    Module.finrank (ZMod p)
      (LinearMap.range (sandwich π ι (j.comp (pairWordForm p x y)))) ≤ 1 := by
  rw [normalized_pairWordForm]
  exact compressed_evaluation_rank_le_one _ _ _ _

variable {F M N : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Product of two linear evaluation functionals on the tensor product. -/
def tensorFunctional (e : M →ₗ[F] F) (f : N →ₗ[F] F) : M ⊗[F] N →ₗ[F] F :=
  (TensorProduct.lid F F).toLinearMap.comp (TensorProduct.map e f)

/-- Tensor products of evaluation words are themselves rank-one evaluation words. -/
theorem tensor_smulRight (e : M →ₗ[F] F) (f : N →ₗ[F] F) (v : M) (w : N) :
    TensorProduct.map (e.smulRight v) (f.smulRight w) =
      (tensorFunctional e f).smulRight (v ⊗ₜ[F] w) := by
  apply TensorProduct.ext'
  intro x y
  simp [tensorFunctional, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, mul_comm]

/-- Rank one is stable under tensoring evaluation words. -/
theorem tensor_evaluation_rank_le_one (e : M →ₗ[F] F) (f : N →ₗ[F] F) (v : M) (w : N) :
    Module.finrank F
      (LinearMap.range (TensorProduct.map (e.smulRight v) (f.smulRight w))) ≤ 1 := by
  rw [tensor_smulRight]
  exact finrank_range_smulRight_le_one _ _

end AsymptoticSierksma
