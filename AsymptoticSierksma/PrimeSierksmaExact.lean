module
public import AsymptoticSierksma.PrimeSierksma
public import AsymptoticSierksma.CountSpecialization

/-! The continuous odd-prime theorem on the original labeled simplex,
with unordered partitions represented using the conventional color type. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Equality transport of the displayed simplex dimension preserves continuity. -/
theorem continuous_simplexDimensionCast {n N : ℕ} {D : Type*} [TopologicalSpace D]
    (h : n=N) (f : RealSimplex (Fin (N+1))→D) (hf : Continuous f) :
    Continuous (simplexDimensionCast h f) := by
  subst N
  exact hf

/-- The end-to-end asymptotic Sierksma lower bound for every odd prime,
counting actual unordered partitions of all original simplex vertices.
The sole map hypothesis is continuity. -/
theorem continuous_prime_sierksma (p d : ℕ) [Fact p.Prime] (hp : 2<p)
    (f : RealSimplex (Fin ((p-1)*(d+1)+1)) → Fin d → ℝ) (hf : Continuous f) :
    p^((p-1)*(d+1)) ≤
      4^((p-1)*(d+1)) * Nat.factorial (p-1) *
        tverbergPartitionCount ((p-1)*(d+1)) p f := by
  have heven := prime_top_dimension_even p d hp
  have hpos : 0<(p-1)*(d+1) := Nat.mul_pos (by omega) (Nat.succ_pos d)
  obtain ⟨k,hk⟩ : ∃k,2*(k+1)=(p-1)*(d+1) := by
    refine ⟨((p-1)*(d+1))/2-1,?_⟩
    omega
  have hdim : 2*(k+1)=Fintype.card (Option (Fin d))*(p-1) := by
    simpa only [Fintype.card_option,Fintype.card_fin,Nat.mul_comm] using hk
  have h := continuous_prime_count_even p k hp hdim
    (simplexDimensionCast hk f) (continuous_simplexDimensionCast hk f hf)
  rw [zmod_partition_count_eq,tverbergPartitionCount_dimensionCast,hk] at h
  simpa only [mul_assoc] using h

/-- The previously displayed prime target proposition is now certified. -/
theorem primeSierksmaTarget_proved : PrimeSierksmaTarget := by
  intro p d inst hp
  dsimp only
  intro f hf
  exact continuous_prime_sierksma p d hp f hf

end AsymptoticSierksma
