module

public import AsymptoticSierksma.Compression
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Matrix realization of the common compression

This transfers the actual kernel/image compression to finite matrices. The
same rectangular matrices preserve identity and annihilate every conjugate
sum. No estimate for the quotient dimension is assumed or encoded here.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The exact kernel/image quotient for a matrix action. -/
abbrev MatrixCompressionSpace (p a : ℕ) (A : Matrix I I F) :=
  Subquotient
    (LinearMap.range ((A.toLin' - 1) ^ a))
    (LinearMap.ker ((A.toLin' - 1) ^ (p - a)))

/-- Cyclic relative trace on matrices; `B` is an inverse of the action `A`. -/
def matrixCyclicTrace (p : ℕ) (A B W : Matrix I I F) : Matrix I I F :=
  ∑ j ∈ Finset.range p, B ^ j * W * A ^ j

/-- The common compression exists as two rectangular matrices, with their
size equal to the dimension of the exact manuscript subquotient. -/
theorem exists_matrix_cyclic_compression {p a : ℕ} [CharP F p]
    (hp : p.Prime) (ha : a ≤ p) (A B : Matrix I I F)
    (hAB : A * B = 1) (hBA : B * A = 1) (hAp : A ^ p = 1) :
    let n := Module.finrank F (MatrixCompressionSpace p a A)
    ∃ (L : Matrix (Fin n) I F) (R : Matrix I (Fin n) F),
      L * R = 1 ∧
      (∀ W : Matrix I I F, L * matrixCyclicTrace p A B W * R = 0) ∧
      (∀ W : Matrix I I F, (L * W * R).rank ≤ W.rank) := by
  let τ : (I → F) ≃ₗ[F] (I → F) :=
    Matrix.toLin'OfInv (M := B) (M' := A) hBA hAB
  have hτ : (τ : Module.End F (I → F)) ^ p = 1 := by
    change A.toLin' ^ p = 1
    rw [← Matrix.toLin'_pow, hAp]
    simp
    rfl
  obtain ⟨ι, π, hπι, hkill⟩ := exists_cyclic_compression hp ha τ hτ
  let C := MatrixCompressionSpace p a A
  let bm := Pi.basisFun F I
  let bc := Module.finBasis F C
  let L := LinearMap.toMatrix bm bc π
  let R := LinearMap.toMatrix bc bm ι
  refine ⟨L, R, ?_, ?_, ?_⟩
  · have hc := LinearMap.toMatrix_comp bc bm bc π ι
    exact hc.symm.trans ((congrArg (LinearMap.toMatrix bc bc) hπι).trans
      (LinearMap.toMatrix_id bc))
  · intro W
    have htrace :
        LinearMap.toMatrix bm bm (cyclicTrace p τ W.toLin') =
          matrixCyclicTrace p A B W := by
      change LinearMap.toMatrix' (cyclicTrace p τ W.toLin') = _
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_toMatrix']
      simp only [matrixCyclicTrace, map_sum, Matrix.toLin'_mul, Matrix.toLin'_pow]
      rfl
    have hc₁ := LinearMap.toMatrix_comp bc bm bc π ((cyclicTrace p τ W.toLin').comp ι)
    have hc₂ := LinearMap.toMatrix_comp bc bm bm (cyclicTrace p τ W.toLin') ι
    rw [hc₂, htrace] at hc₁
    have hz := congrArg (LinearMap.toMatrix bc bc) (hkill W.toLin')
    exact (Matrix.mul_assoc L (matrixCyclicTrace p A B W) R).trans
      (hc₁.symm.trans (hz.trans (map_zero _)))
  · intro W
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end AsymptoticSierksma
