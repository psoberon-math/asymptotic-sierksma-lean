module
public import AsymptoticSierksma.AffineConditionalAsymptotic
public import AsymptoticSierksma.PrecedingPrimeLogGap

/-! The affine factorial bound for every positive number of parts. -/

@[expose] public section
namespace AsymptoticSierksma

/-- One exponential loss, depending only on dimension, bounds the factorial
benchmark for the actual count of unordered partitions of the labeled input. -/
theorem affine_all_r_sierksma_asymptotic (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, [NeZero r] →
      ∀ x : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ,
        ((r - 1).factorial : ℝ) ^ d ≤ Real.exp (C * (r : ℝ)) *
          (tverbergPartitionCount ((r - 1) * (d + 1)) r (affineSimplexMap x) : ℝ) := by
  obtain ⟨R, hR⟩ := exists_preceding_prime_log_gap
  exact exists_affine_uniform_loss_of_preceding_primes d R 1 (by simpa using hR)

end AsymptoticSierksma
