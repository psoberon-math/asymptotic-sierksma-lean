module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic

/-! The binomial convolution and polynomial used in Appendix A. -/

@[expose] public section

namespace AsymptoticSierksma

open Finset Polynomial

/-- Split a subset at its `(k+1)`st element.  This is the ordinary natural-number
identity underlying the residue-slice calculation, with no primality hypothesis. -/
theorem binomial_slice_nat (t k l : ℕ) :
    ∑ x ∈ range t, x.choose k * (t - 1 - x).choose l = t.choose (k + l + 1) := by
  induction t generalizing k l with
  | zero => simp
  | succ t ih =>
    cases l with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [sum_range_succ]
      have h : ∑ x ∈ range t, x.choose k = t.choose (k + 1) := by
        simpa using ih k 0
      rw [h]
      simpa [Nat.add_comm] using (Nat.choose_succ_succ t k).symm
    | succ l =>
      rw [sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have split : ∀ x ∈ range t,
          x.choose k * (t - x).choose (l + 1) =
            x.choose k * (t - 1 - x).choose l +
              x.choose k * (t - 1 - x).choose (l + 1) := by
        intro x hx
        have hx' : x < t := mem_range.mp hx
        have ht : t - x = (t - 1 - x) + 1 := by omega
        rw [ht, Nat.choose_succ_succ, mul_add]
      rw [sum_congr rfl split, sum_add_distrib, ih, ih]
      simpa [Nat.add_assoc] using (Nat.choose_succ_succ t (k + l + 1)).symm

/-- The binomial polynomial `X(X−1)⋯(X−k+1)/k!` over `𝔽ₚ`.
Its use below is restricted to `k<p`, so the factorial denominator is nonzero. -/
noncomputable def binomialPoly (p k : ℕ) : Polynomial (ZMod p) :=
  C ((k.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) k

theorem factorial_cast_ne_zero (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, (Fact.out : p.Prime).dvd_factorial,
    not_le]
  exact hk

/-- Evaluation of the binomial polynomial agrees with the natural binomial
coefficient, including the case `m<k`. -/
theorem binomialPoly_eval_nat (p k m : ℕ) [Fact p.Prime] (hk : k < p) :
    (binomialPoly p k).eval (m : ZMod p) = (m.choose k : ZMod p) := by
  rw [binomialPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (factorial_cast_ne_zero p k hk), one_mul]

/-- The degree is the degree prescribed in the paper, with no degree reduction
modulo the relation `X^p=X`. -/
theorem binomialPoly_natDegree (p k : ℕ) [Fact p.Prime] (hk : k < p) :
    (binomialPoly p k).natDegree = k := by
  rw [binomialPoly, natDegree_C_mul (inv_ne_zero (factorial_cast_ne_zero p k hk)),
    descPochhammer_natDegree]

theorem binomialPoly_leadingCoeff (p k : ℕ) [Fact p.Prime] :
    (binomialPoly p k).leadingCoeff = (k.factorial : ZMod p)⁻¹ := by
  rw [binomialPoly, leadingCoeff_mul, leadingCoeff_C,
    (monic_descPochhammer (ZMod p) k).leadingCoeff, mul_one]

/-- The finite residue-slice convolution, now as an equality in `𝔽ₚ`. -/
theorem binomialPoly_slice (p t k l : ℕ) [Fact p.Prime]
    (hk : k < p) (hl : l < p) (hkl : k + l + 1 < p) :
    (∑ x ∈ range t,
      (binomialPoly p k).eval (x : ZMod p) *
        (binomialPoly p l).eval ((t - 1 - x : ℕ) : ZMod p)) =
      (binomialPoly p (k + l + 1)).eval (t : ZMod p) := by
  simp_rw [binomialPoly_eval_nat p k _ hk, binomialPoly_eval_nat p l _ hl,
    binomialPoly_eval_nat p (k + l + 1) _ hkl]
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    congrArg (fun n : ℕ => (n : ZMod p)) (binomial_slice_nat t k l)

/-- The same slice formula with subtraction performed in the field, as in the
test polynomial `binom X k * binom (-Y−1) l` from Appendix A. -/
theorem binomialPoly_slice_sub (p t k l : ℕ) [Fact p.Prime]
    (hk : k < p) (hl : l < p) (hkl : k + l + 1 < p) :
    (∑ x ∈ range t,
      (binomialPoly p k).eval (x : ZMod p) *
        (binomialPoly p l).eval ((t : ZMod p) - x - 1)) =
      (binomialPoly p (k + l + 1)).eval (t : ZMod p) := by
  rw [← binomialPoly_slice p t k l hk hl hkl]
  apply sum_congr rfl
  intro x hx
  have hx' : x < t := mem_range.mp hx
  have ht : (t : ZMod p) - x - 1 = ((t - 1 - x : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : x ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t),
      Nat.cast_one]
    ring
  rw [ht]

end AsymptoticSierksma
