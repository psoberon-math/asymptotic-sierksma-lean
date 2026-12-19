module

public import AsymptoticSierksma.Binomial
public import AsymptoticSierksma.PowerSums

/-! The nonzero leading-coefficient test at the end of Appendix A's
fixed-polynomial argument. -/

public section

namespace AsymptoticSierksma

open Polynomial

/-- The finite-field weighted binomial test extracts the leading coefficient
of a polynomial of degree at most `p−2`. -/
theorem weighted_binomial_sum (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (R : Polynomial (ZMod p)) (hR : R.natDegree ≤ p - 2) :
    (∑ t : ZMod p, (t + 1) * R.eval t *
      (binomialPoly p (p - 2 - R.natDegree)).eval t) =
      -R.leadingCoeff * ((p - 2 - R.natDegree).factorial : ZMod p)⁻¹ := by
  have hk : p - 2 - R.natDegree < p := by omega
  have hd : R.natDegree + (binomialPoly p (p - 2 - R.natDegree)).natDegree =
      p - 2 := by rw [binomialPoly_natDegree p _ hk]; omega
  have hprod : (R * binomialPoly p (p - 2 - R.natDegree)).natDegree ≤ p - 2 := by
    calc
      _ ≤ R.natDegree + (binomialPoly p (p - 2 - R.natDegree)).natDegree :=
        natDegree_mul_le
      _ = p - 2 := hd
  calc
    _ = ∑ t : ZMod p, (t + 1) *
        (R * binomialPoly p (p - 2 - R.natDegree)).eval t := by
      simp only [eval_mul, mul_assoc]
    _ = -(R * binomialPoly p (p - 2 - R.natDegree)).coeff (p - 2) :=
      weighted_sum_eval p hp 1 _ hprod
    _ = -R.leadingCoeff * ((p - 2 - R.natDegree).factorial : ZMod p)⁻¹ := by
      have hc := coeff_mul_degree_add_degree R (binomialPoly p (p - 2 - R.natDegree))
      rw [hd] at hc
      rw [hc, binomialPoly_leadingCoeff, neg_mul]

/-- In particular the test cannot vanish on a nonzero fixed polynomial.
This is uniform in the prime and in the polynomial, not a computation for
individual sample primes. -/
theorem weighted_binomial_sum_ne_zero (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (R : Polynomial (ZMod p)) (hR : R.natDegree ≤ p - 2) (hR0 : R ≠ 0) :
    (∑ t : ZMod p, (t + 1) * R.eval t *
      (binomialPoly p (p - 2 - R.natDegree)).eval t) ≠ 0 := by
  rw [weighted_binomial_sum p hp R hR]
  exact mul_ne_zero (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hR0))
    (inv_ne_zero (factorial_cast_ne_zero p _ (by omega)))

end AsymptoticSierksma
