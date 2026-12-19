module

public import AsymptoticSierksma.Pairing
public import AsymptoticSierksma.WordRank
public import AsymptoticSierksma.TensorMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The univariate translation matrices form the additive translation action. -/
theorem shiftCoeffs_add {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (c d : K) :
    shiftCoeffs n (c + d) = shiftCoeffs n c * shiftCoeffs n d := by
  apply LinearMap.ext
  intro v
  funext i
  have he : shiftCoeffs n (c+d) v = shiftCoeffs n c (shiftCoeffs n d v) := by
    apply Polynomial.injective_ofFn n
    simp only [ofFn_shiftCoeffs, Polynomial.taylor_taylor]
  exact congrFun he i

@[simp] theorem shiftCoeffs_zero {K : Type*} [Field K] [DecidableEq K] (n : ℕ) :
    shiftCoeffs n (0 : K) = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  have he : shiftCoeffs n (0 : K) v = v := by
    apply Polynomial.injective_ofFn n
    simp
  exact congrFun he i

/-- The matrix of simultaneous translation on bounded multivariate polynomials.
Columns are the translated monomials, in the actual `WordExponent` basis. -/
def wordTranslationMatrix (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  tensorMatrix (ι := Fin k × Fin 2)
    (LinearMap.toMatrix' (shiftCoeffs ((p-1)/2) c))

@[simp] theorem wordTranslationMatrix_zero (p k : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 0 = 1 := by
  simp [wordTranslationMatrix, shiftCoeffs_zero, LinearMap.toMatrix'_one]

theorem wordTranslationMatrix_add (p k : ℕ) [Fact p.Prime] (c d : ZMod p) :
    wordTranslationMatrix p k (c+d) =
      wordTranslationMatrix p k c * wordTranslationMatrix p k d := by
  simp only [wordTranslationMatrix, shiftCoeffs_add, LinearMap.toMatrix'_mul, tensorMatrix_mul]

theorem wordTranslationMatrix_one_pow (p k n : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 1 ^ n = wordTranslationMatrix p k (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, wordTranslationMatrix_add]

@[simp] theorem wordTranslationMatrix_one_pow_prime (p k : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 1 ^ p = 1 := by
  simp [wordTranslationMatrix_one_pow]

/-- A translated monomial evaluated at `x` is the corresponding matrix column
paired with the original monomial evaluation vector. -/
theorem shift_matrix_evaluation {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (c x : K) (j : Fin n) :
    (x+c)^j.val = ∑ i : Fin n,
      (LinearMap.toMatrix' (shiftCoeffs n c)) i j * x ^ i.val := by
  symm
  simpa only [LinearMap.toMatrix'_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    eval_shiftCoeffs n c (Pi.single j 1) x

/-- Covariance of the monomial evaluation vector for any number of pairs. -/
theorem wordEvaluation_translate (p k : ℕ) [Fact p.Prime]
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordEvaluation p k (fun i => w i + c) =
      (wordTranslationMatrix p k c).transpose *ᵥ wordEvaluation p k w := by
  funext e
  simp only [wordEvaluation, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    wordTranslationMatrix, tensorMatrix]
  simp_rw [shift_matrix_evaluation ((p-1)/2) c]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact Finset.prod_mul_distrib

/-- The linear pair weights are unchanged by simultaneous translation. -/
theorem wordWeight_translate (p k : ℕ)
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordWeight p k (fun i => w i + c) = wordWeight p k w := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only
  congr 1
  ring

/-- Exact matrix covariance of the actual word evaluation. -/
theorem wordMatrix_translate (p k : ℕ) [Fact p.Prime]
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordMatrix p k (fun i => w i + c) =
      (wordTranslationMatrix p k c).transpose * wordMatrix p k w *
        wordTranslationMatrix p k c := by
  ext e f
  simp only [wordMatrix, wordWeight_translate, wordEvaluation_translate,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  ring

end AsymptoticSierksma
