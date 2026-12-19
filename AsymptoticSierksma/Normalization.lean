module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open LinearMap (BilinForm)

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M]

/-- Convert a bilinear form to an endomorphism using a fixed nondegenerate
reference form. The reference itself becomes the identity. -/
def normalizeForm (B : BilinForm K M) (hB : B.Nondegenerate) :
    BilinForm K M →ₗ[K] Module.End K M where
  toFun F := (B.toDual hB).symm.toLinearMap.comp F
  map_add' F G := by ext x; simp
  map_smul' c F := by ext x; simp

@[simp] theorem normalizeForm_reference (B : BilinForm K M) (hB : B.Nondegenerate) :
    normalizeForm B hB B = LinearMap.id := by
  ext x
  exact (B.toDual hB).symm_apply_apply x

theorem pairing_normalizeForm (B : BilinForm K M) (hB : B.Nondegenerate)
    (F : BilinForm K M) (x y : M) :
    B (normalizeForm B hB F x) y = F x y :=
  BilinForm.apply_toDual_symm_apply (hB := hB) (F x) y

/-- Simultaneous change of variables in a bilinear form. -/
def transportForm (e : M ≃ₗ[K] M) (F : BilinForm K M) : BilinForm K M :=
  (F.comp e.toLinearMap e.toLinearMap)

/-- Under an isometry of the reference form, translation of both polynomial
arguments becomes conjugation of the normalized endomorphism. -/
theorem normalizeForm_transport (B : BilinForm K M) (hB : B.Nondegenerate)
    (e : M ≃ₗ[K] M) (he : ∀ x y, B (e x) (e y) = B x y)
    (F : BilinForm K M) :
    normalizeForm B hB (transportForm e F) =
      e.symm.toLinearMap.comp ((normalizeForm B hB F).comp e.toLinearMap) := by
  ext x
  apply (B.toDual hB).injective
  ext y
  change B (normalizeForm B hB (transportForm e F) x) y =
    B (e.symm (normalizeForm B hB F (e x))) y
  rw [pairing_normalizeForm]
  change F (e x) (e y) = _
  rw [← he]
  simp only [LinearEquiv.apply_symm_apply]
  exact (pairing_normalizeForm B hB F (e x) (e y)).symm

end AsymptoticSierksma
