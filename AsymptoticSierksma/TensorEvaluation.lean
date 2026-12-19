module
public import AsymptoticSierksma.QuantitativeQuotient
public import AsymptoticSierksma.TensorTranslation
public import AsymptoticSierksma.RationalBound

/-!
# Literal tensor-space cyclic evaluation

The one-factor space is the free vector space on the colors, modulo the
all-colors vector. The domain below is its actual `PiTensorProduct`, and
the cyclic action is the tensor product of the genuine one-factor color
translations. Thus the norm assertion concerns every tensor vector.
-/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The full cyclic evaluation lemma on the literal tensor space, with
rank at most one on every word tensor and the quantitative dimension bound. -/
theorem cyclic_evaluation_tensor (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_quotient_norm p k hp
  let e := wordQuotientTensorEquiv (ZMod p) (Fin k × Fin 2) (ZMod p)
  refine ⟨n, E.comp e.symm.toLinearMap, hdim, ?_, ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum,
      apply_ite, map_zero, e, wordQuotientTensorEquiv_symm_wordTensor] using href
  · intro z
    change E (e.symm (∑ t : ZMod p,
      colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z)) = 0
    rw [map_sum]
    simp_rw [e, wordQuotientTensorEquiv_symm_translation]
    exact hnorm (e.symm z)
  · intro w
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      wordQuotientTensorEquiv_symm_wordTensor] using hrank w

/-- The same literal tensor theorem with the manuscript's rational bound
written directly as `(p/4)^(2*k) ≤ dim`. -/
theorem cyclic_evaluation_tensor_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      ((p : ℚ)/4)^(2*k) ≤ n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,hE⟩ := cyclic_evaluation_tensor p k hp
  exact ⟨n,E,(nat_rank_bound_iff_rational p (2*k) n).mp hdim,hE⟩

end AsymptoticSierksma
