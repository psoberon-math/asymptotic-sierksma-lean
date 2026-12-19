module
public import AsymptoticSierksma.PrecedingPrime
public import PrimeNumberTheoremAnd.MediumPNT

/-! The numerical input to the affine asymptotic estimate. The PNT+ proof
supplies a quantitative error term for the actual Chebyshev function. -/

@[expose] public section
namespace AsymptoticSierksma

/-- Every sufficiently large integer has an odd preceding prime with
logarithmic loss at most the integer itself. -/
theorem exists_preceding_prime_log_gap :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ r ∧
        ((r - p : ℕ) : ℝ) * Real.log (r : ℝ) ≤ (r : ℝ) :=
  preceding_prime_of_mediumPNT MediumPNT

end AsymptoticSierksma
