module
public import AsymptoticSierksma.OddPrimePowerSierksma
public import AsymptoticSierksma.BinaryPrimePowerSierksma
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The full continuous prime-power count with the exact staircase factor.
There is no supported-cochain, Euler, general-position or affine premise. -/
theorem continuous_primePower_sierksma (p k d : ℕ) [Fact p.Prime] (hk : 0<k)
    (f : RealSimplex (Fin ((p^k-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    (p^k)^((p^k-1)*(d+1)) ≤
      4^((p^k-1)*(d+1)) * Nat.factorial (p^k-1) *
        Nat.multinomial Finset.univ (fun i : Fin k => (d+1)*(p-1)*p^i.val) *
          tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f := by
  have hdeg : manuscriptDegrees p k d = (fun i : Fin k => (d+1)*(p-1)*p^i.val) := by
    funext i
    rfl
  rw [←hdeg]
  by_cases hp : p=2
  · subst p
    exact continuous_binary_primePower_sierksma k d hk f hf
  · exact continuous_odd_primePower_sierksma p k d
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)) hk f hf

/-- The exact prime-power target stated at the start of the continuation. -/
theorem primePowerSierksmaTarget_proved : PrimePowerSierksmaTarget := by
  intro p k d hp hk
  letI : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro f hf
  exact continuous_primePower_sierksma p k d hk f hf

end AsymptoticSierksma
