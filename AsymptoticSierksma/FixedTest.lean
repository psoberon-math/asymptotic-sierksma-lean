module

public import AsymptoticSierksma.BinomialTest
public import AsymptoticSierksma.Pairing
public import AsymptoticSierksma.ResidueSlice
public import AsymptoticSierksma.CutInvariance

/-! The explicit polynomial which detects a nonzero translation-fixed
element in the radical of Appendix A's pairing. -/

@[expose] public section
noncomputable section

namespace AsymptoticSierksma

open scoped BigOperators
open Polynomial Finset

/-- The product of two univariate coefficient vectors, viewed in the degree box. -/
def boxProduct (p : ℕ) (R S : Polynomial (ZMod p)) : PolyBox p :=
  fun ij => R.coeff ij.1.val * S.coeff ij.2.val

theorem eval_boxProduct (p : ℕ) [Fact p.Prime] (R S : Polynomial (ZMod p))
    (hR : R.natDegree < (p - 1) / 2) (hS : S.natDegree < (p - 1) / 2)
    (x y : ZMod p) : evalBox p (boxProduct p R S) x y = R.eval x * S.eval y := by
  have hR' : R.eval x = ∑ i : Fin ((p - 1) / 2), R.coeff i.val * x ^ i.val := by
    nth_rw 1 [← ofFn_comp_toFn_eq_id_of_natDegree_lt hR]
    rw [eval_ofFn_sum]
    rfl
  have hS' : S.eval y = ∑ j : Fin ((p - 1) / 2), S.coeff j.val * y ^ j.val := by
    nth_rw 1 [← ofFn_comp_toFn_eq_id_of_natDegree_lt hS]
    rw [eval_ofFn_sum]
    rfl
  rw [hR', hS']
  simp only [evalBox, boxProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

/-- Appendix A's explicit test polynomial
`binom X (a−1) * binom (−Y−1) (a−1−j)`, represented by its coefficients. -/
def fixedTestBox (p j : ℕ) : PolyBox p :=
  boxProduct p (binomialPoly p ((p - 1) / 2 - 1))
    ((binomialPoly p ((p - 1) / 2 - 1 - j)).comp (-X - 1))

theorem eval_fixedTestBox (p j : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x y : ZMod p) :
    evalBox p (fixedTestBox p j) x y =
      (binomialPoly p ((p - 1) / 2 - 1)).eval x *
        (binomialPoly p ((p - 1) / 2 - 1 - j)).eval (-y - 1) := by
  have ha : 0 < (p - 1) / 2 := by omega
  have hk : (p - 1) / 2 - 1 < p := by omega
  have hl : (p - 1) / 2 - 1 - j < p := by omega
  have hR : (binomialPoly p ((p - 1) / 2 - 1)).natDegree < (p - 1) / 2 := by
    rw [binomialPoly_natDegree p _ hk]
    omega
  have hS : ((binomialPoly p ((p - 1) / 2 - 1 - j)).comp (-X - 1)).natDegree <
      (p - 1) / 2 := by
    have hdeg : (-X - (1 : Polynomial (ZMod p))).natDegree ≤ 1 := by
      calc
        _ ≤ max (-X : Polynomial (ZMod p)).natDegree (1 : Polynomial (ZMod p)).natDegree :=
          natDegree_sub_le _ _
        _ ≤ 1 := by simp
    calc
      _ ≤ (binomialPoly p ((p - 1) / 2 - 1 - j)).natDegree *
          (-X - (1 : Polynomial (ZMod p))).natDegree := natDegree_comp_le
      _ ≤ ((p - 1) / 2 - 1 - j) * 1 := by
        rw [binomialPoly_natDegree p _ hl]
        exact Nat.mul_le_mul_left _ hdeg
      _ < (p - 1) / 2 := by omega
  rw [fixedTestBox, eval_boxProduct p _ _ hR hS, eval_comp]
  simp

/-- Restrict the ordinary polynomial to `Y=0`. -/
def rootPolynomial (p : ℕ) (P : PolyBox p) : Polynomial (ZMod p) :=
  Polynomial.ofFn ((p - 1) / 2)
    (fun i => ∑ j : Fin ((p - 1) / 2), P (i,j) * (0 : ZMod p) ^ j.val)

theorem rootPolynomial_eval (p : ℕ) [Fact p.Prime] (P : PolyBox p) (x : ZMod p) :
    (rootPolynomial p P).eval x = evalBox p P x 0 := by
  rw [rootPolynomial, eval_ofFn_sum]
  simp only [evalBox, sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem rootPolynomial_natDegree (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p) : (rootPolynomial p P).natDegree < (p - 1) / 2 := by
  exact ofFn_natDegree_lt (by omega) _

/-- A nonzero polynomial whose evaluations depend only on `X−Y` has a
nonzero ordinary restriction to `Y=0`. -/
theorem rootPolynomial_ne_zero_of_fixed (p : ℕ) [Fact p.Prime]
    (P : PolyBox p) (hP0 : P ≠ 0)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    rootPolynomial p P ≠ 0 := by
  intro hR
  apply hP0
  apply evalBox_injective p
  funext x y
  change evalBox p P x y = evalBox p 0 x y
  rw [hP, ← rootPolynomial_eval, hR, eval_zero, evalBox_zero]

/-- The manuscript's test polynomial detects the leading coefficient of every
translation-fixed bounded bivariate polynomial. -/
theorem pairing_fixedTestBox (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    pairing p P (fixedTestBox p (rootPolynomial p P).natDegree) =
      -(rootPolynomial p P).leadingCoeff *
        ((p - 2 - (rootPolynomial p P).natDegree).factorial : ZMod p)⁻¹ := by
  let R := rootPolynomial p P
  let j := R.natDegree
  let k := (p - 1) / 2 - 1
  let l := (p - 1) / 2 - 1 - j
  have hj : j < (p - 1) / 2 := rootPolynomial_natDegree p hp P
  have hodd : p % 2 = 1 :=
    (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hk : k < p := by dsimp [k]; omega
  have hl : l < p := by dsimp [l]; omega
  have hkl : k + l + 1 = p - 2 - j := by dsimp [k, l]; omega
  have hklp : k + l + 1 < p := by omega
  have hjp : R.natDegree ≤ p - 2 := by dsimp [j] at hj; omega
  calc
    _ = ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) * R.eval ((x.val : ZMod p) - y.val) *
            (binomialPoly p k).eval (x.val : ZMod p) *
            (binomialPoly p l).eval (-(y.val : ZMod p) - 1)
        else 0 := by
      unfold pairing
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      split_ifs
      · rw [eval_fixedTestBox p _ hp, hP, ← rootPolynomial_eval]
        dsimp [R, j, k, l]
        ring
      · rfl
    _ = ∑ t : Fin p, ∑ x ∈ range t.val,
        ((x : ZMod p) - ((x : ZMod p) - t.val) + 1) *
          R.eval ((x : ZMod p) - ((x : ZMod p) - t.val)) *
          (binomialPoly p k).eval (x : ZMod p) *
          (binomialPoly p l).eval (-((x : ZMod p) - t.val) - 1) :=
      residue_slice_sum p (fun x y => (x-y+1) * R.eval (x-y) *
        (binomialPoly p k).eval x * (binomialPoly p l).eval (-y-1))
    _ = ∑ t : Fin p, ((t.val : ZMod p) + 1) * R.eval (t.val : ZMod p) *
        (binomialPoly p (k + l + 1)).eval (t.val : ZMod p) := by
      apply sum_congr rfl
      intro t ht
      rw [← binomialPoly_slice_sub p t.val k l hk hl hklp]
      simp only [mul_sum]
      apply sum_congr rfl
      intro x hx
      have he : (x : ZMod p) - ((x : ZMod p) - t.val) = (t.val : ZMod p) := by ring
      have he' : -((x : ZMod p) - t.val) - 1 = (t.val : ZMod p) - x - 1 := by ring
      rw [he, he']
      ring
    _ = ∑ t : ZMod p, (t + 1) * R.eval t * (binomialPoly p (p - 2 - j)).eval t := by
      rw [hkl]
      exact sum_fin_eq_sum_zmod p (fun t =>
        (t+1) * R.eval t * (binomialPoly p (p - 2 - j)).eval t)
    _ = _ := weighted_binomial_sum p (by omega) R hjp

/-- Every nonzero bounded-degree polynomial whose evaluations depend only on
`X−Y` is detected by the actual Appendix A pairing. -/
theorem fixed_pairing_test (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P : PolyBox p) (hP0 : P ≠ 0)
    (hP : ∀ x y, evalBox p P x y = evalBox p P (x-y) 0) :
    ∃ Q : PolyBox p, pairing p P Q ≠ 0 := by
  refine ⟨fixedTestBox p (rootPolynomial p P).natDegree, ?_⟩
  rw [pairing_fixedTestBox p hp P hP]
  exact mul_ne_zero
    (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (rootPolynomial_ne_zero_of_fixed p P hP0 hP)))
    (inv_ne_zero (factorial_cast_ne_zero p _ (by omega)))

end AsymptoticSierksma
