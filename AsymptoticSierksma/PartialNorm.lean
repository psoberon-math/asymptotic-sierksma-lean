module
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! A norm in one tensor factor is killed without any invariance condition
on the other factors, including arbitrary (not necessarily pure) errors. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace AsymptoticSierksma
variable {R I : Type*} [CommSemiring R] [DecidableEq I]
  {M N : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- Apply an endomorphism in exactly one factor. -/
def tensorPartialMap (i : I) (T : M i →ₗ[R] M i) :
    (⨂[R] j, M j) →ₗ[R] (⨂[R] j, M j) :=
  PiTensorProduct.map (Function.update (fun j => LinearMap.id : ∀ j, M j →ₗ[R] M j) i T)

/-- Killing a factor kills the entire corresponding partial-norm operator. -/
theorem piTensorMap_comp_partial_eq_zero (L : ∀ j, M j →ₗ[R] N j)
    (i : I) (T : M i →ₗ[R] M i) (h : (L i).comp T = 0) :
    (PiTensorProduct.map L).comp (tensorPartialMap i T) = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    tensorPartialMap, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  apply (PiTensorProduct.tprod R).map_coord_zero i
  simpa only [Function.update_self, LinearMap.comp_apply, LinearMap.zero_apply]
    using LinearMap.congr_fun h (v i)

/-- The whole image of a one-factor norm lies in the product evaluator's
kernel. Other tensor factors are completely unrestricted. -/
theorem partialNorm_range_le_ker (L : ∀ j, M j →ₗ[R] N j)
    (i : I) (T : M i →ₗ[R] M i) (h : (L i).comp T = 0) :
    LinearMap.range (tensorPartialMap i T) ≤ LinearMap.ker (PiTensorProduct.map L) := by
  rintro z ⟨x,rfl⟩
  exact LinearMap.congr_fun (piTensorMap_comp_partial_eq_zero L i T h) x

/-- All sums of partial-norm images are killed by the same evaluator. -/
theorem partialNorm_iSup_le_ker (L : ∀ j, M j →ₗ[R] N j)
    (T : ∀ i, M i →ₗ[R] M i) (h : ∀ i, (L i).comp (T i) = 0) :
    (⨆ i, LinearMap.range (tensorPartialMap i (T i))) ≤
      LinearMap.ker (PiTensorProduct.map L) := by
  exact iSup_le (fun i => partialNorm_range_le_ker L i (T i) (h i))

end AsymptoticSierksma
