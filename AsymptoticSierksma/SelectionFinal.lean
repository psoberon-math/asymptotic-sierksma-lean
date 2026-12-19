module
public import AsymptoticSierksma.SelectionEndpoint
public import AsymptoticSierksma.SelectionPrimeProbability
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The certified first-selection consequence of the continuous prime count,
with no geometric-position, iid-probability, or counting hypothesis left over. -/
theorem first_selection_from_prime_count (d N : ℕ) (hN : d+1 ≤ N)
    (x : Fin N → Fin d → ℝ) :
    ∃ z, Nat.factorial (d+1) * N.choose (d+1) ≤
      (4*(d+1))^(d+1) * (selectionContainingSubsets d N x z).card := by
  have hNpos : 0<N := by omega
  letI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  apply first_selection_of_finite_probability d N hN x
  intro p hp hd
  letI : Fact p.Prime := ⟨hp⟩
  exact selection_prime_finite_probability p d x

end AsymptoticSierksma
