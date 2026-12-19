module

public import AsymptoticSierksma.CyclicEvaluation
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-! Equivalence between the integer certificate and the manuscript's rational rank scale. -/

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Clearing the positive denominator is exact, including exponent zero. -/
theorem nat_rank_bound_iff_rational (p b n : ℕ) :
    p^b ≤ 4^b*n ↔ ((p : ℚ)/4)^b ≤ (n : ℚ) := by
  rw [div_pow, div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 4) b)]
  norm_cast
  rw [mul_comm]

/-- The full cyclic evaluation lemma with the literal rational rank scale. -/
theorem cyclic_evaluation_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      ((p : ℚ)/4)^(2*k) ≤ (n : ℚ) ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  obtain ⟨n, E, hn, hE⟩ := cyclic_evaluation p k hp
  exact ⟨n, E, (nat_rank_bound_iff_rational p (2*k) n).mp hn, hE⟩

end AsymptoticSierksma
