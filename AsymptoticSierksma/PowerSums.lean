module

public import AsymptoticSierksma.Definitions
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace AsymptoticSierksma

/-- Finite-field power sums below the first nonzero exponent. -/
theorem sum_pow_lt (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p - 1) :
    (∑ x : ZMod p, x ^ i) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  simpa using hi

/-- The first nonzero finite-field power sum is minus one. -/
theorem sum_pow_pred (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  simp_rw [ZMod.pow_card_sub_one]
  calc
    _ = ∑ x : ZMod p, ((1 : ZMod p) - if x = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : x = 0 <;> simp [h]
    _ = -1 := by rw [Finset.sum_sub_distrib]; simp

/-- Summing a polynomial below degree `p - 1` over the prime field gives zero. -/
theorem sum_eval_eq_zero (p : ℕ) [Fact p.Prime] (h : Polynomial (ZMod p))
    (hh : h.natDegree < p - 1) : (∑ x : ZMod p, h.eval x) = 0 := by
  simp_rw [h.eval_eq_sum_range]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, sum_pow_lt p i (lt_of_le_of_lt (by simpa using hi) hh), mul_zero]

/-- Summing a polynomial of degree at most `p - 1` extracts its leading possible
coefficient with a minus sign. This includes zero and constant polynomials. -/
theorem sum_eval_eq_neg_coeff (p : ℕ) [Fact p.Prime] (h : Polynomial (ZMod p))
    (hh : h.natDegree ≤ p - 1) :
    (∑ x : ZMod p, h.eval x) = -h.coeff (p - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdeg : h.natDegree < p := by omega
  simp_rw [h.eval_eq_sum_range' hdeg]
  rw [Finset.sum_comm]
  have hsplit : p = (p - 1) + 1 := by omega
  rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hsplit],
    Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range (p - 1), ∑ x : ZMod p, h.coeff i * x ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum, sum_pow_lt p i (Finset.mem_range.mp hi), mul_zero]
  rw [hz, zero_add, ← Finset.mul_sum, sum_pow_pred]
  simp

/-- Appendix A's finite-field extraction formula, in the slightly more general
form with any constant `c` in the linear weight. -/
theorem weighted_sum_eval (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (c : ZMod p) (h : Polynomial (ZMod p)) (hh : h.natDegree ≤ p - 2) :
    (∑ x : ZMod p, (x + c) * h.eval x) = -h.coeff (p - 2) := by
  have hh' : h.natDegree < p - 1 := by omega
  have hdeg : (Polynomial.X * h).natDegree ≤ p - 1 := by
    calc
      (Polynomial.X * h).natDegree ≤ Polynomial.X.natDegree + h.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ p - 1 := by simp only [Polynomial.natDegree_X]; omega
  have hs := sum_eval_eq_neg_coeff p (Polynomial.X * h) hdeg
  have hs0 := sum_eval_eq_zero p h hh'
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hs
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs0, mul_zero, add_zero, hs]
  congr 1
  have he : p - 1 = (p - 2) + 1 := by omega
  rw [he, Polynomial.coeff_X_mul]

/-- The weighted sum vanishes in the degree range used to make the pairing
well-defined on the color quotient. -/
theorem weighted_sum_eval_eq_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (c : ZMod p) (h : Polynomial (ZMod p)) (hh : h.natDegree ≤ p - 3) :
    (∑ x : ZMod p, (x + c) * h.eval x) = 0 := by
  rw [weighted_sum_eval p (by omega) c h (by omega)]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Moving the cut of an ordered cyclic pair sum by one leaves it unchanged
when the row and column sums at the moved color agree. In applications both
sums are zero. The kernel need not be symmetric. -/
theorem ordered_pair_sum_rotate {R : Type*} [AddCommGroup R] (n : ℕ)
    (f : Fin (n + 1) → Fin (n + 1) → R)
    (h : (∑ j, f 0 j) = ∑ i, f i 0) :
    (∑ i, ∑ j, if i < j then f (finRotate (n + 1) i) (finRotate (n + 1) j) else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  have hrot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have hs : (∑ j : Fin n, f 0 j.succ) = ∑ i : Fin n, f i.succ 0 := by
    simpa only [Fin.sum_univ_succ, add_left_cancel_iff] using h
  have hlast (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt.mpr (Fin.le_last _)
  conv_lhs =>
    simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_last, ite_true,
      hlast, lt_self_iff_false, ite_false, finRotate_last, hrot,
      Fin.castSucc_lt_castSucc_iff, Finset.sum_const_zero, add_zero]
  conv_rhs =>
    simp only [Fin.sum_univ_succ, Fin.succ_pos, ite_true, Fin.not_lt_zero, ite_false,
      Fin.succ_lt_succ_iff, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_add_distrib, hs]
  abel

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Weighted monomials below the extraction degree sum to zero. -/
theorem weighted_sum_monomial_eq_zero (p : ℕ) [Fact p.Prime]
    (c : ZMod p) (k : ℕ) (hk : k + 1 < p - 1) :
    (∑ x : ZMod p, (x + c) * x ^ k) = 0 := by
  simp_rw [add_mul, ← pow_succ']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pow_lt p (k + 1) hk, sum_pow_lt p k (by omega)]
  simp

/-- A bilinear weighted power sum; the degree bound is uniform in `p`. -/
theorem weighted_sum_poly_product (p : ℕ) [Fact p.Prime]
    (m n : ℕ) (hmn : m + n ≤ p - 1) (c : ZMod p)
    (u : Fin m → ZMod p) (v : Fin n → ZMod p) :
    (∑ x : ZMod p, (x + c) * (∑ i, u i * x ^ i.val) *
      (∑ j, v j * x ^ j.val)) = 0 := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hdeg : i.val + j.val + 1 < p - 1 := by omega
  calc
    _ = (u j * v i) * ∑ x : ZMod p, (x + c) * x ^ (i.val + j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [pow_add]
      ring
    _ = 0 := by rw [weighted_sum_monomial_eq_zero p c _ hdeg, mul_zero]

/-- Evaluation as a univariate polynomial in the first coordinate. -/
theorem evalBox_sum_first (p : ℕ) (P : PolyBox p) (x y : ZMod p) :
    evalBox p P x y = ∑ i, (∑ j, P (i, j) * y ^ j.val) * x ^ i.val := by
  simp only [evalBox, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Evaluation as a univariate polynomial in the second coordinate. -/
theorem evalBox_sum_second (p : ℕ) (P : PolyBox p) (x y : ZMod p) :
    evalBox p P x y = ∑ j, (∑ i, P (i, j) * x ^ i.val) * y ^ j.val := by
  simp only [evalBox, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Summing the Appendix A rank-one form in its first color gives zero. -/
theorem pairing_sum_first_color (p : ℕ) [Fact p.Prime]
    (P Q : PolyBox p) (y : ZMod p) :
    (∑ x : ZMod p, (x - y + 1) * evalBox p P x y * evalBox p Q x y) = 0 := by
  simp_rw [evalBox_sum_first]
  have h := weighted_sum_poly_product p ((p - 1) / 2) ((p - 1) / 2)
    (by omega) (-y + 1) (fun i => ∑ j, P (i,j) * y ^ j.val)
    (fun i => ∑ j, Q (i,j) * y ^ j.val)
  simpa only [sub_eq_add_neg, add_assoc] using h

/-- Summing the Appendix A rank-one form in its second color gives zero. -/
theorem pairing_sum_second_color (p : ℕ) [Fact p.Prime]
    (P Q : PolyBox p) (x : ZMod p) :
    (∑ y : ZMod p, (x - y + 1) * evalBox p P x y * evalBox p Q x y) = 0 := by
  simp_rw [evalBox_sum_second]
  have h := weighted_sum_poly_product p ((p - 1) / 2) ((p - 1) / 2)
    (by omega) (-x - 1) (fun j => ∑ i, P (i,j) * x ^ i.val)
    (fun j => ∑ i, Q (i,j) * x ^ i.val)
  calc
    _ = -(∑ y : ZMod p, (y + (-x - 1)) * (∑ j, (∑ i, P (i,j) * x ^ i.val) * y ^ j.val) *
      (∑ j, (∑ i, Q (i,j) * x ^ i.val) * y ^ j.val)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = 0 := by rw [h, neg_zero]

end AsymptoticSierksma
