module

public import AsymptoticSierksma.BlockDecomposition

/-!
# Uniqueness of finite Jordan block multiplicities

Second differences of kernel dimensions recover every positive block size.
The zero-sized block is deliberately excluded: it is the zero vector space
and has no detectable multiplicity.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The number of blocks of a prescribed size in a finite indexed family. -/
def blockMultiplicity {ι : Type*} [Fintype ι] (sizes : ι → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => sizes i = k)).card

/-- A positive block size is detected by one second difference of `min(s,k)`. -/
theorem min_second_difference (s k : ℕ) (hk : 0 < k) :
    (2 : ℤ) * (min s k : ℕ) - (min s (k - 1) : ℕ) - (min s (k + 1) : ℕ) =
      if s = k then 1 else 0 := by
  split_ifs with hs <;> omega

/-- Kernel dimensions recover the multiplicity of each positive block size. -/
theorem kernel_profile_second_difference {ι : Type*} [Fintype ι]
    (sizes : ι → ℕ) (k : ℕ) (hk : 0 < k) :
    (2 : ℤ) * (∑ i, min (sizes i) k : ℕ) -
        (∑ i, min (sizes i) (k - 1) : ℕ) -
        (∑ i, min (sizes i) (k + 1) : ℕ) = blockMultiplicity sizes k := by
  simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [min_second_difference _ k hk]
  simp [blockMultiplicity, Finset.sum_boole]

/-- Equal kernel profiles imply equal positive block multiplicities. -/
theorem blockMultiplicity_eq_of_profiles {ι κ : Type*} [Fintype ι] [Fintype κ]
    (sizes : ι → ℕ) (sizes' : κ → ℕ)
    (h : ∀ n, ∑ i, min (sizes i) n = ∑ j, min (sizes' j) n)
    (k : ℕ) (hk : 0 < k) :
    blockMultiplicity sizes k = blockMultiplicity sizes' k := by
  apply Int.ofNat_inj.mp
  rw [← kernel_profile_second_difference sizes k hk,
    ← kernel_profile_second_difference sizes' k hk, h k, h (k - 1), h (k + 1)]

/-- Similar direct sums of actual nilpotent shift blocks have the same
multiplicity of every positive size. No Jordan classification theorem is assumed. -/
theorem blockMultiplicity_eq_of_similarity {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] (sizes : ι → ℕ) (sizes' : κ → ℕ)
    (e : (∀ i, Fin (sizes i) → F) ≃ₗ[F] (∀ j, Fin (sizes' j) → F))
    (he : e.toLinearMap.comp (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)) =
      (LinearMap.piMap (fun j => shiftBy F (sizes' j) 1)).comp e.toLinearMap)
    (k : ℕ) (hk : 0 < k) :
    blockMultiplicity sizes k = blockMultiplicity sizes' k := by
  apply blockMultiplicity_eq_of_profiles sizes sizes' _ k hk
  intro n
  have h := (intertwiningKerEquiv e _ _ (intertwining_pow e _ _ he n)).finrank_eq
  rw [finrank_ker_piMap_pow, finrank_ker_piMap_pow] at h
  simpa only [finrank_ker_shift] using h

/-- The canonical multiset of positive block sizes; zero-sized summands are omitted. -/
def positiveBlockProfile {ι : Type*} [Fintype ι] (sizes : ι → ℕ) : Multiset ℕ :=
  (Finset.univ.val.map sizes).filter (fun k => 0 < k)

/-- Positive multiplicities are the counts in the canonical block multiset. -/
theorem positiveBlockProfile_count {ι : Type*} [Fintype ι]
    (sizes : ι → ℕ) (k : ℕ) :
    (positiveBlockProfile sizes).count k = if 0 < k then blockMultiplicity sizes k else 0 := by
  simp only [positiveBlockProfile, Multiset.count_filter]
  split_ifs with hk
  · simp [Multiset.count_map, blockMultiplicity, ← Finset.filter_val, eq_comm]
  · rfl

/-- Similarity determines the canonical multiset of positive Jordan block sizes. -/
theorem positiveBlockProfile_eq_of_similarity {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] (sizes : ι → ℕ) (sizes' : κ → ℕ)
    (e : (∀ i, Fin (sizes i) → F) ≃ₗ[F] (∀ j, Fin (sizes' j) → F))
    (he : e.toLinearMap.comp (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)) =
      (LinearMap.piMap (fun j => shiftBy F (sizes' j) 1)).comp e.toLinearMap) :
    positiveBlockProfile sizes = positiveBlockProfile sizes' := by
  apply Multiset.ext.mpr
  intro k
  simp only [positiveBlockProfile_count]
  split_ifs with hk
  · exact blockMultiplicity_eq_of_similarity sizes sizes' e he k hk
  · rfl

end AsymptoticSierksma

