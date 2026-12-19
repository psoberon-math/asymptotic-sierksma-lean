module
public import AsymptoticSierksma.SharpMinima
public import AsymptoticSierksma.ClusterExact

/-! Worst-case factorial sandwiches. The minima are over all actual maps,
and the upper bound is supplied by the explicit clustered configuration. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The explicit clustered configuration realizes the factorial benchmark,
so the genuine affine minimum is at most that benchmark. -/
theorem affineMinimumPartitionCount_le_factorial (d r : ℕ) [NeZero r] :
    affineMinimumPartitionCount d r≤(r-1).factorial^d := by
  have h := affineMinimumPartitionCount_le d r (clusterConfiguration d r)
  rwa [clustered_exact_count] at h

/-- The same configuration is continuous and therefore also bounds the
continuous minimum, for every positive number of parts. -/
theorem continuousMinimumPartitionCount_le_factorial (d r : ℕ) [NeZero r] :
    continuousMinimumPartitionCount d r≤(r-1).factorial^d :=
  (continuousMinimumPartitionCount_le_affine d r).trans (affineMinimumPartitionCount_le_factorial d r)

/-- The genuine affine worst-case count lies between the Sierksma benchmark
and that benchmark times one exponential loss depending only on dimension. -/
theorem sharp_affine_sandwich (d : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀r : ℕ,[NeZero r] →
      Real.exp (-(C*(r:ℝ)))*((r-1).factorial:ℝ)^d≤(affineMinimumPartitionCount d r:ℝ) ∧
      affineMinimumPartitionCount d r≤(r-1).factorial^d := by
  obtain ⟨C,hC,h⟩ := affineMinimumPartitionCount_factorial_lower d
  refine ⟨C,hC,?_⟩
  intro r _
  refine ⟨?_,affineMinimumPartitionCount_le_factorial d r⟩
  rw [Real.exp_neg,←div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h r)

/-- The genuine continuous worst-case count at every prime power has an
explicit exponential lower loss and the exact factorial upper benchmark. -/
theorem sharp_continuous_primePower_sandwich (p k d : ℕ) [Fact p.Prime] (hk : 0<k) :
    (p^k-1).factorial^d≤16^((p^k-1)*(d+1))*continuousMinimumPartitionCount d (p^k) ∧
    continuousMinimumPartitionCount d (p^k)≤(p^k-1).factorial^d :=
  ⟨continuousMinimumPartitionCount_primePower_lower p k d hk,
    continuousMinimumPartitionCount_le_factorial d (p^k)⟩

end AsymptoticSierksma
