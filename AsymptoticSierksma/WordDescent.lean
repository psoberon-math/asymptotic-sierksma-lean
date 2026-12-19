module

public import AsymptoticSierksma.WordRank
public import AsymptoticSierksma.PowerSums

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Extract one color coordinate from a monomial evaluation. -/
theorem wordEvaluation_update (p k : ℕ) (w : Fin k × Fin 2 → ZMod p)
    (i : Fin k × Fin 2) (x : ZMod p) (e : WordExponent p k) :
    wordEvaluation p k (Function.update w i x) e =
      (∏ j ∈ Finset.univ.erase i, w j ^ (e j).val) * x ^ (e i).val := by
  classical
  unfold wordEvaluation
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
  rw [Function.update_of_ne hj]

/-- Extract the weight factor involving the changed color. -/
theorem wordWeight_update (p k : ℕ) (w : Fin k × Fin 2 → ZMod p)
    (i : Fin k) (b : Fin 2) (x : ZMod p) :
    wordWeight p k (Function.update w (i,b) x) =
      (∏ j ∈ Finset.univ.erase i, (w (j,0) - w (j,1) + 1)) *
        (Function.update w (i,b) x (i,0) - Function.update w (i,b) x (i,1) + 1) := by
  classical
  unfold wordWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne, hji]

/-- The actual word-matrix evaluation kills the sum of the colors in any
coordinate. Consequently it descends to the tensor power of the color quotient. -/
theorem wordMatrix_sum_update_eq_zero (p k : ℕ) [Fact p.Prime]
    (w : Fin k × Fin 2 → ZMod p) (i : Fin k × Fin 2) :
    (∑ x : ZMod p, wordMatrix p k (Function.update w i x)) = 0 := by
  classical
  ext e f
  simp only [Matrix.sum_apply, Matrix.zero_apply, wordMatrix]
  obtain ⟨i,b⟩ := i
  have hdeg : (e (i,b)).val + (f (i,b)).val + 1 < p - 1 := by
    have he := (e (i,b)).isLt
    have hf := (f (i,b)).isLt
    omega
  simp_rw [wordWeight_update, wordEvaluation_update]
  let C : ZMod p := (∏ j ∈ Finset.univ.erase i, (w (j,0) - w (j,1) + 1)) *
    (∏ j ∈ Finset.univ.erase (i,b), w j ^ (e j).val) *
    (∏ j ∈ Finset.univ.erase (i,b), w j ^ (f j).val)
  fin_cases b
  · have h := weighted_sum_monomial_eq_zero p (-w (i,1) + 1)
      ((e (i,0)).val + (f (i,0)).val) hdeg
    calc
      _ = C * ∑ x : ZMod p, (x + (-w (i,1) + 1)) *
          x ^ ((e (i,0)).val + (f (i,0)).val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [C, pow_add, Function.update_apply, Prod.mk.injEq, true_and, Fin.ext_iff]
        norm_num at *
        ring
      _ = 0 := by rw [h, mul_zero]
  · have h := weighted_sum_monomial_eq_zero p (-w (i,0) - 1)
      ((e (i,1)).val + (f (i,1)).val) hdeg
    calc
      _ = -C * ∑ x : ZMod p, (x + (-w (i,0) - 1)) *
          x ^ ((e (i,1)).val + (f (i,1)).val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [C, pow_add, Function.update_apply, Prod.mk.injEq, true_and, Fin.ext_iff]
        norm_num at *
        ring
      _ = 0 := by rw [h, mul_zero]

end AsymptoticSierksma
