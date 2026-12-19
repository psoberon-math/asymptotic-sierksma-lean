module
public import AsymptoticSierksma.SharpSandwich
public import AsymptoticSierksma.UniformGap

/-! The preceding-prime threshold is absolute. Below it, one successful
partition suffices once the uniform base dominates the threshold. -/
@[expose] public section
namespace AsymptoticSierksma

/-- One integer base works in every positive dimension and for every
number of parts at least two, including configurations with repeated images. -/
theorem uniform_affine_sierksma :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ d r : ℕ, [NeZero r] → 1 ≤ d → 2 ≤ r →
      ∀ x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ,
        (r-1).factorial^d ≤ A^((r-1)*(d+1)) *
          tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  obtain ⟨R, hR⟩ := exists_preceding_prime_log_gap
  obtain ⟨B, hB⟩ := exists_nat_gt (16 * Real.exp 2)
  let A := max (R + 1) B
  have hA : 1 ≤ A := le_trans (by omega) (le_max_left (R + 1) B)
  have hlarge : 16 * Real.exp 2 ≤ (A : ℝ) :=
    hB.le.trans (Nat.cast_le.mpr (le_max_right (R + 1) B))
  refine ⟨A, hA, ?_⟩
  intro d r _ hd hr x
  by_cases h : R ≤ r
  · obtain ⟨p, hp, hp2, hpr, hgap⟩ := hR r h
    let : Fact p.Prime := ⟨hp⟩
    exact affine_uniform_of_gap hd hr hp.pos hpr hgap hlarge
      (affine_all_r_sierksma r p d hp2 hpr x)
  · have hbase : r-1 ≤ A := le_trans (by omega) (le_max_left (R + 1) B)
    calc
      (r-1).factorial^d ≤ ((r-1)^(r-1))^d :=
        Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
      _ ≤ (A^(r-1))^d := Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase _) _
      _ = A^((r-1)*d) := (pow_mul ..).symm
      _ ≤ A^((r-1)*(d+1)) := pow_le_pow_right₀ hA (Nat.mul_le_mul_left _ (Nat.le_succ d))
      _ ≤ _ := by
        simpa only [mul_one] using Nat.mul_le_mul_left (A^((r-1)*(d+1)))
          (affine_partition_exists_all_r r d x)

/-- The attained minimum has the same uniform loss and the exact clustered
upper bound. -/
theorem uniform_affine_sandwich :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ d r : ℕ, [NeZero r] → 1 ≤ d → 2 ≤ r →
      (r-1).factorial^d ≤ A^((r-1)*(d+1)) * affineMinimumPartitionCount d r ∧
      affineMinimumPartitionCount d r ≤ (r-1).factorial^d := by
  obtain ⟨A, hA, h⟩ := uniform_affine_sierksma
  refine ⟨A, hA, ?_⟩
  intro d r _ hd hr
  obtain ⟨x, hx⟩ := affineMinimumPartitionCount_attained d r
  exact ⟨hx ▸ h d r hd hr x, affineMinimumPartitionCount_le_factorial d r⟩

end AsymptoticSierksma
