module

public import AsymptoticSierksma.TensorNewton
public import AsymptoticSierksma.TensorDifference
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.Fin.Tuple.Basic

/-! The tensor product of one coefficient space and a tensor-power coefficient
space is the next tensor power, with the actual product matrix action. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
open Matrix

namespace AsymptoticSierksma

/-- Tensor-product coordinates followed by concatenation of the first index. -/
def tensorPowerSuccEquiv (F α : Type*) [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) :
    (α → F) ⊗[F] ((Fin b → α) → F) ≃ₗ[F] ((Fin (b+1) → α) → F) :=
  ((Pi.basisFun F α).tensorProduct (Pi.basisFun F (Fin b → α))).equivFun.trans
    (LinearEquiv.funCongrLeft F F (Fin.consEquiv (fun _ : Fin (b+1) => α)).symm)

theorem tensorPowerSuccEquiv_tmul (F α : Type*) [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) (u : α → F) (v : (Fin b → α) → F) (f : Fin (b+1) → α) :
    tensorPowerSuccEquiv F α b (u ⊗ₜ[F] v) f = u (f 0) * v (Fin.tail f) := by
  simp [tensorPowerSuccEquiv, Module.Basis.equivFun_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- Multiplication by the product matrix splits into the first coordinate
and the remaining tensor factors. -/
theorem tensorMatrix_succ_mulVec {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    (b : ℕ) (A : Matrix α α F) (u : α → F) (v : (Fin b → α) → F)
    (f : Fin (b+1) → α) :
    (tensorMatrix (ι := Fin (b+1)) A *ᵥ (fun g => u (g 0) * v (Fin.tail g))) f =
      (A *ᵥ u) (f 0) * (tensorMatrix (ι := Fin b) A *ᵥ v) (Fin.tail f) := by
  simp only [Matrix.mulVec, dotProduct, tensorMatrix]
  rw [← (Fin.consEquiv (fun _ : Fin (b+1) => α)).sum_comp
    (fun g => (∏ i, A (f i) (g i)) * (u (g 0) * v (Fin.tail g)))]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro g hg
  change (A (f 0) i * ∏ j, A (f j.succ) (g j)) * (u i * v g) =
    A (f 0) i * u i * ((∏ j, A (f j.succ) (g j)) * v g)
  ring

/-- The coordinate equivalence intertwines the actual tensor-product action
and the matrix of the next tensor power. -/
theorem tensorPowerSuccEquiv_intertwines {F α : Type*} [Field F]
    [Fintype α] [DecidableEq α] (b : ℕ) (A : Matrix α α F) :
    (tensorPowerSuccEquiv F α b).toLinearMap.comp
        (TensorProduct.map A.toLin' (tensorMatrix (ι := Fin b) A).toLin') =
      (tensorMatrix (ι := Fin (b+1)) A).toLin'.comp
        (tensorPowerSuccEquiv F α b).toLinearMap := by
  apply TensorProduct.ext'
  intro u v
  funext f
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    tensorPowerSuccEquiv_tmul, Matrix.toLin'_apply]
  rw [show tensorPowerSuccEquiv F α b (u ⊗ₜ[F] v) =
    (fun g => u (g 0) * v (Fin.tail g)) from funext (tensorPowerSuccEquiv_tmul F α b u v)]
  exact (tensorMatrix_succ_mulVec b A u v f).symm

/-- Subtracting the identity transports the actual nilpotent difference. -/
theorem tensorPowerSuccEquiv_difference {F α : Type*} [Field F]
    [Fintype α] [DecidableEq α] (b : ℕ) (A : Matrix α α F) :
    (tensorPowerSuccEquiv F α b).toLinearMap.comp
        (TensorProduct.map A.toLin' (tensorMatrix (ι := Fin b) A).toLin' - 1) =
      ((tensorMatrix (ι := Fin (b+1)) A).toLin' - 1).comp
        (tensorPowerSuccEquiv F α b).toLinearMap := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, tensorPowerSuccEquiv_intertwines]
  simp [Module.End.one_eq_id]

/-- The two-factor Jordan difference in the block estimate is similar to
the actual next tensor-power matrix difference. -/
theorem tensorPowerSuccEquiv_jordanDifference (F : Type*) [Field F] (a b : ℕ) :
    (tensorPowerSuccEquiv F (Fin a) b).toLinearMap.comp
        (tensorDifference (shiftBy F a 1)
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1)) =
      ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix F a)).toLin' - 1).comp
        (tensorPowerSuccEquiv F (Fin a) b).toLinearMap := by
  have hA : 1 + shiftBy F a 1 = (jordanActionMatrix F a).toLin' := by
    rw [jordanActionMatrix, Matrix.toLin'_toMatrix']
    exact add_comm _ _
  have hB : 1 + ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1) =
      (tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' := by abel
  rw [tensorDifference, hA, hB]
  exact tensorPowerSuccEquiv_difference b (jordanActionMatrix F a)

/-- Exact numerical bridge for iterating the block-by-block lower bound. -/
theorem tensorPower_compressionDimension_succ (F : Type*) [Field F] (a b : ℕ) :
    compressionDimension a
        (tensorDifference (shiftBy F a 1)
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix F a)).toLin' - 1)) =
      compressionDimension a
        ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix F a)).toLin' - 1) :=
  compressionDimension_similarity a (tensorPowerSuccEquiv F (Fin a) b) _ _
    (tensorPowerSuccEquiv_jordanDifference F a b)

end AsymptoticSierksma
