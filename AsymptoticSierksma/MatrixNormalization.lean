module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Mathlib.Tactic

/-! An invariant nonsingular Gram matrix identifies bilinear forms with
endomorphisms. Congruence under translation becomes conjugation under this
single linear identification. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Left multiplication by the inverse reference Gram matrix. -/
def normalizeMatrix (A : Matrix n n F) : Matrix n n F →ₗ[F] Matrix n n F :=
  mulLeftLinearMap n F A⁻¹

@[simp] theorem normalizeMatrix_apply (A W : Matrix n n F) :
    normalizeMatrix A W = A⁻¹ * W := rfl

/-- The reference form itself is sent to the identity. -/
theorem normalizeMatrix_reference (A : Matrix n n F) (hA : IsUnit A) :
    normalizeMatrix A A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- The normalization is one linear map for every word and every error term. -/
theorem normalizeMatrix_add (A W U : Matrix n n F) :
    normalizeMatrix A (W+U) = normalizeMatrix A W + normalizeMatrix A U :=
  (normalizeMatrix A).map_add W U

theorem normalizeMatrix_smul (A W : Matrix n n F) (c : F) :
    normalizeMatrix A (c • W) = c • normalizeMatrix A W :=
  (normalizeMatrix A).map_smul c W

/-- Invariance of the reference form gives the intertwining identity needed
to turn congruence into conjugation. -/
theorem inverse_gram_intertwines (A T : Matrix n n F)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    A⁻¹ * T.transpose = T⁻¹ * A⁻¹ := by
  have hAi : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hiA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hTi : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hTi' : T * (T⁻¹ * A⁻¹) = A⁻¹ := by
    rw [← Matrix.mul_assoc, hTi, Matrix.one_mul]
  have h := congrArg (fun W => A⁻¹ * W * (T⁻¹ * A⁻¹)) hInv
  simpa only [Matrix.mul_assoc, hTi', hAi, hiA, Matrix.one_mul, Matrix.mul_one] using h

/-- Congruence by an isometry becomes conjugation after normalization. -/
theorem normalizeMatrix_conjugate (A T W : Matrix n n F)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    normalizeMatrix A (T.transpose * W * T) =
      T⁻¹ * normalizeMatrix A W * T := by
  simp only [normalizeMatrix_apply]
  rw [← Matrix.mul_assoc A⁻¹, ← Matrix.mul_assoc A⁻¹,
    inverse_gram_intertwines A T hA hT hInv]
  simp only [Matrix.mul_assoc]

/-- All powers preserve the same reference form. -/
theorem gram_invariant_pow (A T : Matrix n n F)
    (hInv : T.transpose * A * T = A) (j : ℕ) :
    (T^j).transpose * A * T^j = A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Matrix.transpose_mul]
    calc
      _ = T.transpose * ((T^j).transpose * A * T^j) * T := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [ih, hInv]

/-- An entire cyclic congruence sum becomes the same cyclic conjugate sum.
The statement is uniform in the number of summands and can therefore be used
on any tensor factor. -/
theorem normalizeMatrix_cyclic_sum (A T W : Matrix n n F) (q : ℕ)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    normalizeMatrix A (∑ j ∈ Finset.range q, (T^j).transpose * W * T^j) =
      ∑ j ∈ Finset.range q, (T⁻¹)^j * normalizeMatrix A W * T^j := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [normalizeMatrix_conjugate A (T^j) W hA (hT.pow j)
    (gram_invariant_pow A T hInv j), ← Matrix.inv_pow']

end AsymptoticSierksma
