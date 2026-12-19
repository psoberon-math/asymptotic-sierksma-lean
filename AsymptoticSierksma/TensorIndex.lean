module
public import AsymptoticSierksma.TensorMatrix
public import AsymptoticSierksma.BlockDecomposition
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reindexing tensor factors does not change the product matrix. -/
theorem tensorMatrix_reindex {F ι κ α : Type*} [CommSemiring F]
    [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix α α F) :
    Matrix.reindex (Equiv.arrowCongr e (Equiv.refl α)) (Equiv.arrowCongr e (Equiv.refl α))
      (tensorMatrix (ι := ι) A) = tensorMatrix (ι := κ) A := by
  ext x y
  change (∏ i : ι, A (x (e i)) (y (e i))) = ∏ j : κ, A (x j) (y j)
  exact e.prod_comp (fun j => A (x j) (y j))

/-- A permutation of tensor-factor indices gives a similarity of the
corresponding nilpotent differences. -/
theorem tensorMatrix_difference_similarity {F ι κ α : Type*} [Field F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (e : ι ≃ κ) (A : Matrix α α F) :
    let E := LinearEquiv.funCongrLeft F F (Equiv.arrowCongr e (Equiv.refl α)).symm
    E.toLinearMap.comp ((tensorMatrix (ι := ι) A).toLin' - 1) =
      ((tensorMatrix (ι := κ) A).toLin' - 1).comp E.toLinearMap := by
  classical
  dsimp only
  rw [← tensorMatrix_reindex e A, Matrix.toLin'_reindex]
  apply LinearMap.ext
  intro v
  funext i
  simp [LinearMap.comp_apply, LinearEquiv.funCongrLeft, LinearMap.funLeft, Equiv.arrowCongr, Function.comp_def]

/-- The kernel/image dimension is independent of the indexing of the factors. -/
theorem compressionDimension_tensorMatrix_reindex {F ι κ α : Type*} [Field F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (a : ℕ) (e : ι ≃ κ) (A : Matrix α α F) :
    compressionDimension a ((tensorMatrix (ι := ι) A).toLin' - 1) =
      compressionDimension a ((tensorMatrix (ι := κ) A).toLin' - 1) := by
  exact compressionDimension_similarity a
    (LinearEquiv.funCongrLeft F F (Equiv.arrowCongr e (Equiv.refl α)).symm)
    _ _ (tensorMatrix_difference_similarity e A)

end AsymptoticSierksma
