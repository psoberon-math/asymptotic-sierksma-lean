module
public import AsymptoticSierksma.PrimeSierksmaExact
public import AsymptoticSierksma.BinarySierksma
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The requested continuous bound for every prime, including two. -/
theorem continuous_prime_sierksma_all (p d : ℕ) [Fact p.Prime]
    (f : RealSimplex (Fin ((p-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*Nat.factorial (p-1)*
      tverbergPartitionCount ((p-1)*(d+1)) p f := by
  by_cases hp : p=2
  · subst p
    have hd : d+1=(2-1)*(d+1) := by omega
    have h := continuous_binary_sierksma_uniform d (simplexDimensionCast hd f)
      (continuous_simplexDimensionCast hd f hf)
    rw [tverbergPartitionCount_dimensionCast] at h
    simpa only [Nat.reduceSub,Nat.one_mul] using h
  · exact continuous_prime_sierksma p d
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)) f hf

end AsymptoticSierksma
