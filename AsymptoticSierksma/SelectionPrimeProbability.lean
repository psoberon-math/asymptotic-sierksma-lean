module
public import AsymptoticSierksma.SelectionBoundedProbability
public import AsymptoticSierksma.AffineBoundedPrime
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The exact finite numerator from the prime count survives padding and exchangeability. -/
theorem selection_prime_finite_probability {I : Type*} [Fintype I] [Nonempty I]
    (p d : ℕ) [Fact p.Prime] (x : I → Fin d → ℝ) :
    ∃ L : ℕ, p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*L ∧
      (L:ℚ)*((p.factorial:ℚ)*((d+1).factorial:ℚ)^p)/((p*(d+1)).factorial:ℚ) ≤
        uniformCountingProbability (fun w : Fin p → Fin (d+1) → I =>
          (⋂ i, iidBlockHull (d+1) x (w i)).Nonempty) :=
  selection_probability_of_bounded p d x (affine_bounded_prime_count p d)

/-- At a point maximizing the one-block iid depth, the exact prime lower bound
divided by the number of equal-block partitions is at most the Helly upper bound. -/
theorem first_selection_finite_inequality {I : Type*} [Fintype I] [Nonempty I]
    (p d : ℕ) [Fact p.Prime] (hd : d < p) (x : I → Fin d → ℝ) :
    ∃ z : Fin d → ℝ,
      let depth := fun y => uniformCountingProbability (fun w : Fin (d+1) → I =>
        y ∈ iidBlockHull (d+1) x w)
      let L := (p:ℚ)^((p-1)*(d+1)) / ((4:ℚ)^((p-1)*(d+1))*(p-1).factorial)
      let A := ((p*(d+1)).factorial:ℚ) / ((p.factorial:ℚ)*((d+1).factorial:ℚ)^p)
      (∀ y, depth y ≤ depth z) ∧ L / A ≤ (p.choose d:ℚ)*(depth z)^(p-d) := by
  obtain ⟨z,hmax,hup⟩ := iidCoordinateHull_probability_upper_at_max d p hd.le x
  refine ⟨z,hmax,?_⟩
  obtain ⟨l,hL,hl⟩ := selection_prime_finite_probability p d x
  have hc : (p:ℚ)^((p-1)*(d+1)) ≤
      (4:ℚ)^((p-1)*(d+1))*(p-1).factorial*(l:ℚ) := by exact_mod_cast hL
  have h : (p:ℚ)^((p-1)*(d+1))/((4:ℚ)^((p-1)*(d+1))*(p-1).factorial) ≤ l := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [mul_comm (l:ℚ)] using hc
  dsimp only
  rw [div_div_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)).trans
    (hl.trans hup)
end AsymptoticSierksma
