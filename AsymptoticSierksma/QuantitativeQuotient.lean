module
public import AsymptoticSierksma.WordNorm
public import AsymptoticSierksma.CyclicEvaluation

/-! The full quantitative cyclic evaluation lemma as a linear map on the
actual quotient by the coordinate color-sum relations. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A genuine quotient-linear evaluation with the full quantitative lower
bound, the reference normalization, cyclic annihilation, and word rank bound. -/
theorem cyclic_evaluation_quotient (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p,
        E (∑ t : ZMod p, wordClass (ZMod p) (Fin k × Fin 2) (ZMod p)
          (fun i => w i+t)) = 0) ∧
      (∀ w, (E (wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨E,hE⟩ := cyclic_evaluation_quotient_algebra p k hp
  exact ⟨cyclicCompressionDimension p k, E, cyclicCompressionDimension_lower_bound p k hp, hE⟩

/-- The full quantitative quotient theorem kills the cyclic norm of every
vector, not only the displayed word generators. -/
theorem cyclic_evaluation_quotient_norm (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, wordTranslationQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) t z) = 0) ∧
      (∀ w, (E (wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_quotient p k hp
  exact ⟨n,E,hdim,href,wordQuotient_norm_zero_of_word_norm E hnorm,hrank⟩

end AsymptoticSierksma
