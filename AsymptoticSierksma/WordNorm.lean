module

public import AsymptoticSierksma.WordQuotient
public import Mathlib.Algebra.Group.Equiv.Basic

/-! Simultaneous color translation descends to the word quotient, and
vanishing of the norm on word generators implies vanishing on every vector. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable (F I J : Type*) [CommRing F] [DecidableEq I]
    [Fintype J] [AddCommGroup J]

/-- Translation preserves the defining relation in each color coordinate. -/
theorem shifted_wordClass_sum_update (t : J) (w : I → J) (i : I) :
    (∑ x : J, wordClass F I J (fun j => Function.update w i x j + t)) = 0 := by
  have hu (x : J) : (fun j => Function.update w i x j + t) =
      Function.update (fun j => w j + t) i (x+t) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hu]
  calc
    _ = ∑ x : J, wordClass F I J (Function.update (fun j => w j+t) i x) :=
      Equiv.sum_comp (Equiv.addRight t) (fun x => wordClass F I J
        (Function.update (fun j => w j+t) i x))
    _ = 0 := wordClass_sum_update (fun j => w j+t) i

/-- Simultaneous translation on the actual quotient, defined by its universal
property rather than assumed to preserve the relations. -/
def wordTranslationQuotient (t : J) :
    WordQuotient F I J →ₗ[F] WordQuotient F I J :=
  wordQuotientLift (fun w => wordClass F I J (fun i => w i+t))
    (shifted_wordClass_sum_update F I J t)

@[simp]
theorem wordTranslationQuotient_wordClass (t : J) (w : I → J) :
    wordTranslationQuotient F I J t (wordClass F I J w) =
      wordClass F I J (fun i => w i+t) := by
  exact wordQuotientLift_wordClass _ _ w

@[simp]
theorem wordTranslationQuotient_zero :
    wordTranslationQuotient F I J 0 = LinearMap.id := by
  apply wordQuotient_ext
  intro w
  simp

/-- These maps form the actual additive color-translation action. -/
theorem wordTranslationQuotient_add (s t : J) :
    wordTranslationQuotient F I J (s+t) =
      (wordTranslationQuotient F I J s).comp (wordTranslationQuotient F I J t) := by
  apply wordQuotient_ext
  intro w
  simp only [LinearMap.comp_apply, wordTranslationQuotient_wordClass]
  congr 1
  funext i
  abel

/-- Every translation is invertible on the quotient. -/
def wordTranslationEquiv (t : J) : WordQuotient F I J ≃ₗ[F] WordQuotient F I J where
  toFun := wordTranslationQuotient F I J t
  invFun := wordTranslationQuotient F I J (-t)
  left_inv := by
    intro z
    have h := LinearMap.congr_fun (wordTranslationQuotient_add F I J (-t) t) z
    simpa only [neg_add_cancel, wordTranslationQuotient_zero, LinearMap.id_apply,
      LinearMap.comp_apply] using h.symm
  right_inv := by
    intro z
    have h := LinearMap.congr_fun (wordTranslationQuotient_add F I J t (-t)) z
    simpa only [add_neg_cancel, wordTranslationQuotient_zero, LinearMap.id_apply,
      LinearMap.comp_apply] using h.symm
  map_add' := (wordTranslationQuotient F I J t).map_add
  map_smul' := (wordTranslationQuotient F I J t).map_smul

/-- The cyclic/group norm as a linear operator on the whole quotient. -/
def wordQuotientNorm : WordQuotient F I J →ₗ[F] WordQuotient F I J :=
  ∑ t : J, wordTranslationQuotient F I J t

@[simp]
theorem wordQuotientNorm_apply (z : WordQuotient F I J) :
    wordQuotientNorm F I J z = ∑ t : J, wordTranslationQuotient F I J t z := by
  simp [wordQuotientNorm]

@[simp]
theorem wordQuotientNorm_wordClass (w : I → J) :
    wordQuotientNorm F I J (wordClass F I J w) =
      ∑ t : J, wordClass F I J (fun i => w i+t) := by
  simp

variable {F I J}
variable {N : Type*} [AddCommGroup N] [Module F N]

/-- Checking word norms suffices to annihilate the norm of every quotient
vector, by linearity and the proved quotient universal property. -/
theorem wordQuotient_norm_zero_of_word_norm
    (E : WordQuotient F I J →ₗ[F] N)
    (hE : ∀ w : I → J, E (∑ t : J, wordClass F I J (fun i => w i+t)) = 0) :
    ∀ z : WordQuotient F I J,
      E (∑ t : J, wordTranslationQuotient F I J t z) = 0 := by
  have h : E.comp (wordQuotientNorm F I J) = 0 := by
    apply wordQuotient_ext
    intro w
    simpa only [LinearMap.comp_apply, wordQuotientNorm_wordClass, LinearMap.zero_apply]
      using hE w
  intro z
  simpa only [LinearMap.comp_apply, wordQuotientNorm_apply, LinearMap.zero_apply]
    using LinearMap.congr_fun h z

end AsymptoticSierksma
