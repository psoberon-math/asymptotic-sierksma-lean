module

public import AsymptoticSierksma.Staircase
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! The exact multinomial count of the actual staircase step words. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exponent vector recording the multiplicity of each label in a word. -/
def wordMultiplicity {N : ℕ} (w : Fin N → I) : I →₀ ℕ :=
  ∑ t, Finsupp.single (w t) 1

omit [Fintype I] in
@[simp]
theorem wordMultiplicity_apply {N : ℕ} (w : Fin N → I) (i : I) :
    wordMultiplicity w i = (Finset.univ.filter (fun t => w t = i)).card := by
  simp [wordMultiplicity, Finsupp.single_apply, eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem prod_X_word {N : ℕ} (w : Fin N → I) :
    (∏ t, MvPolynomial.X (w t) : MvPolynomial I ℕ) =
      MvPolynomial.monomial (wordMultiplicity w) 1 := by
  symm
  exact MvPolynomial.monomial_sum_one _ _

/-- The count is obtained by coefficient extraction, not assumed in the path definition. -/
theorem card_staircaseWord (n : I → ℕ) :
    Fintype.card (StaircaseWord n) = Nat.multinomial Finset.univ n := by
  let d : I →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have hd (i : I) : d i = n i := rfl
  have hsum : d.sum (fun _ m => m) = ∑ i, n i := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  have hmulti : d.multinomial = Nat.multinomial Finset.univ n := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    rfl
  have hc := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d (∑ i, n i)
  rw [hsum, ite_eq_left rfl, hmulti, Fintype.sum_pow] at hc
  simp_rw [MvPolynomial.coeff_sum, prod_X_word, MvPolynomial.coeff_monomial] at hc
  have he (w : Fin (∑ i, n i) → I) :
      wordMultiplicity w = d ↔
        ∀ i, (Finset.univ.filter (fun t => w t = i)).card = n i := by
    constructor
    · intro h i
      simpa only [wordMultiplicity_apply, hd] using DFunLike.congr_fun h i
    · intro h
      ext i
      simpa only [wordMultiplicity_apply, hd] using h i
  simp_rw [he] at hc
  simpa only [Fintype.card_subtype, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one, mul_zero, Nat.cast_id] using hc

/-- The manuscript's factorial expression for the number of top simplices. -/
theorem card_staircaseWord_factorial (n : I → ℕ) :
    Fintype.card (StaircaseWord n) =
      (∑ i, n i).factorial / ∏ i, (n i).factorial := by
  rw [card_staircaseWord]
  rfl

/-- The integral form is useful without introducing division. -/
theorem card_staircaseWord_spec (n : I → ℕ) :
    (∏ i, (n i).factorial) * Fintype.card (StaircaseWord n) =
      (∑ i, n i).factorial := by
  rw [card_staircaseWord]
  exact Nat.multinomial_spec _ _

end AsymptoticSierksma
