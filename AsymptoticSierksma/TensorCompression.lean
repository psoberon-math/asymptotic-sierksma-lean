module

public import AsymptoticSierksma.Compression
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Tensor factors and rank-one words

The common compression can be tensored without imposing invariance on other
factors. A weighted evaluation form has one-dimensional image before and after
any fixed pre- and post-composition.
-/

@[expose] public section

namespace AsymptoticSierksma

open LinearMap
open scoped TensorProduct

variable {F M₁ M₂ C₁ C₂ : Type*} [Field F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    [AddCommGroup C₁] [Module F C₁] [AddCommGroup C₂] [Module F C₂]

/-- Compression commutes with tensor products of operators. -/
theorem tensor_sandwich (π₁ : M₁ →ₗ[F] C₁) (ι₁ : C₁ →ₗ[F] M₁)
    (π₂ : M₂ →ₗ[F] C₂) (ι₂ : C₂ →ₗ[F] M₂)
    (L₁ : M₁ →ₗ[F] M₁) (L₂ : M₂ →ₗ[F] M₂) :
    sandwich (TensorProduct.map π₁ π₂) (TensorProduct.map ι₁ ι₂)
        (TensorProduct.map L₁ L₂) =
      TensorProduct.map (sandwich π₁ ι₁ L₁) (sandwich π₂ ι₂ L₂) := by
  change (TensorProduct.map π₁ π₂).comp
      ((TensorProduct.map L₁ L₂).comp (TensorProduct.map ι₁ ι₂)) =
    TensorProduct.map (π₁.comp (L₁.comp ι₁)) (π₂.comp (L₂.comp ι₂))
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]

/-- Tensoring two common compressions still preserves identity. -/
theorem tensor_compression_identity (π₁ : M₁ →ₗ[F] C₁) (ι₁ : C₁ →ₗ[F] M₁)
    (π₂ : M₂ →ₗ[F] C₂) (ι₂ : C₂ →ₗ[F] M₂)
    (h₁ : π₁.comp ι₁ = LinearMap.id) (h₂ : π₂.comp ι₂ = LinearMap.id) :
    (TensorProduct.map π₁ π₂).comp (TensorProduct.map ι₁ ι₂) = LinearMap.id := by
  rw [← TensorProduct.map_comp, h₁, h₂, TensorProduct.map_id]

/-- A zero compressed factor kills a partial tensor error; the other factor is arbitrary. -/
theorem tensor_compression_zero_left (π₁ : M₁ →ₗ[F] C₁) (ι₁ : C₁ →ₗ[F] M₁)
    (π₂ : M₂ →ₗ[F] C₂) (ι₂ : C₂ →ₗ[F] M₂)
    (L₁ : M₁ →ₗ[F] M₁) (L₂ : M₂ →ₗ[F] M₂)
    (h₁ : sandwich π₁ ι₁ L₁ = 0) :
    sandwich (TensorProduct.map π₁ π₂) (TensorProduct.map ι₁ ι₂)
        (TensorProduct.map L₁ L₂) = 0 := by
  rw [tensor_sandwich, h₁, TensorProduct.map_zero_left]

/-- The symmetric partial-error statement. -/
theorem tensor_compression_zero_right (π₁ : M₁ →ₗ[F] C₁) (ι₁ : C₁ →ₗ[F] M₁)
    (π₂ : M₂ →ₗ[F] C₂) (ι₂ : C₂ →ₗ[F] M₂)
    (L₁ : M₁ →ₗ[F] M₁) (L₂ : M₂ →ₗ[F] M₂)
    (h₂ : sandwich π₂ ι₂ L₂ = 0) :
    sandwich (TensorProduct.map π₁ π₂) (TensorProduct.map ι₁ ι₂)
        (TensorProduct.map L₁ L₂) = 0 := by
  rw [tensor_sandwich, h₂, TensorProduct.map_zero_right]

variable {M N Q : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [AddCommGroup Q] [Module F Q]

/-- An evaluation operator has image contained in the span of its output vector. -/
theorem rank_smulRight_le_one (e : M →ₗ[F] F) (v : N) :
    LinearMap.rank (e.smulRight v) ≤ 1 := by
  have hr : LinearMap.range (e.smulRight v) ≤ Submodule.span F {v} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  exact (Submodule.rank_mono hr).trans (by simpa using rank_span_le (R := F) ({v} : Set N))

/-- The finite-dimensional rank of an evaluation operator is at most one. -/
theorem finrank_range_smulRight_le_one (e : M →ₗ[F] F) (v : N) :
    Module.finrank F (LinearMap.range (e.smulRight v)) ≤ 1 := by
  exact Module.finrank_le_of_rank_le (rank_smulRight_le_one e v)

/-- Pre- and post-composition retain the explicit rank-one form. -/
theorem sandwich_smulRight (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (e : M →ₗ[F] F) (v : M) :
    sandwich π ι (e.smulRight v) = (e.comp ι).smulRight (π v) := by
  ext x
  simp [sandwich]

/-- In particular every weighted evaluation word remains rank at most one after compression. -/
theorem compressed_evaluation_rank_le_one (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (e : M →ₗ[F] F) (v : M) :
    Module.finrank F (LinearMap.range (sandwich π ι (e.smulRight v))) ≤ 1 := by
  rw [sandwich_smulRight]
  exact finrank_range_smulRight_le_one _ _

end AsymptoticSierksma
