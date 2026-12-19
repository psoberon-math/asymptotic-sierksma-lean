module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Tensor product matrix in the product basis, indexed by functions. -/
def tensorMatrix {F ι α : Type*} [CommSemiring F] [Fintype ι]
    (A : Matrix α α F) : Matrix (ι → α) (ι → α) F :=
  fun e f => ∏ i, A (e i) (f i)

theorem tensorMatrix_mul {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (A B : Matrix α α F) :
    tensorMatrix (ι := ι) (A * B) = tensorMatrix (ι := ι) A * tensorMatrix (ι := ι) B := by
  ext e f
  simp only [tensorMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro g hg
  exact Finset.prod_mul_distrib

@[simp] theorem tensorMatrix_one {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [DecidableEq α] :
    tensorMatrix (ι := ι) (1 : Matrix α α F) = 1 := by
  ext e f
  classical
  simp only [tensorMatrix, Matrix.one_apply]
  by_cases h : e = f
  · subst f
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

/-- Tensoring an explicit inverse gives an inverse in every number of factors. -/
theorem tensorMatrix_mul_inverse {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A B : Matrix α α F) (hAB : A * B = 1) :
    tensorMatrix (ι := ι) A * tensorMatrix (ι := ι) B = 1 := by
  rw [← tensorMatrix_mul, hAB, tensorMatrix_one]

theorem tensorMatrix_isUnit {F ι α : Type*} [CommRing F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Matrix α α F) (hA : IsUnit A) :
    IsUnit (tensorMatrix (ι := ι) A) := by
  obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hA
  exact isUnit_iff_exists_inv.mpr
    ⟨tensorMatrix (ι := ι) B, tensorMatrix_mul_inverse A B hB⟩

end AsymptoticSierksma
