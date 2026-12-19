module
public import AsymptoticSierksma.NewtonBasis
public import AsymptoticSierksma.WordAction
public import AsymptoticSierksma.FullEvaluation
public import AsymptoticSierksma.BlockDecomposition
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Matrix of a size-n unipotent Jordan block, in descending-shift convention. -/
def jordanActionMatrix (F : Type*) [Field F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  (shiftBy F n 1 + 1).toMatrix'

/-- Newton coordinates intertwine ordinary translation and the unipotent
Jordan action, before taking tensor powers. -/
theorem newton_matrix_intertwines (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    (newtonBasis p n hn).equivFun.toLinearMap.toMatrix' *
      (shiftCoeffs n (1 : ZMod p)).toMatrix' =
    jordanActionMatrix (ZMod p) n *
      (newtonBasis p n hn).equivFun.toLinearMap.toMatrix' := by
  have h := shiftCoeffs_jordan p n hn
  let E := (newtonBasis p n hn).equivFun.toLinearMap
  have he : E * shiftCoeffs n (1 : ZMod p) = (shiftBy (ZMod p) n 1 + 1) * E := by
    change E * (shiftCoeffs n (1 : ZMod p) - 1) = shiftBy (ZMod p) n 1 * E at h
    calc
      _ = E * (shiftCoeffs n (1 : ZMod p) - 1) + E := by rw [mul_sub, mul_one, sub_add_cancel]
      _ = shiftBy (ZMod p) n 1 * E + E := by rw [h]
      _ = _ := by rw [add_mul, one_mul]
  simpa only [LinearMap.toMatrix'_mul, jordanActionMatrix] using
    congrArg (LinearMap.toMatrix') he

/-- The actual tensor Jordan action on the same exponent indexing as the
polynomial word space. -/
def tensorJordanActionMatrix (p k : ℕ) [Fact p.Prime] :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  tensorMatrix (ι := Fin k × Fin 2) (jordanActionMatrix (ZMod p) ((p-1)/2))

/-- The tensor Newton change of coordinates. -/
def tensorNewtonEquiv (p k : ℕ) [Fact p.Prime] :
    WordSpace p k ≃ₗ[ZMod p] WordSpace p k :=
  let e := (newtonBasis p ((p-1)/2) (by omega)).equivFun
  let E := tensorMatrix (ι := Fin k × Fin 2) e.toLinearMap.toMatrix'
  let F := tensorMatrix (ι := Fin k × Fin 2) e.symm.toLinearMap.toMatrix'
  Matrix.toLin'OfInv (M := F) (M' := E)
    (by
      rw [← tensorMatrix_mul, ← LinearMap.toMatrix'_mul]
      have h : e.symm.toLinearMap * e.toLinearMap = 1 := by ext x; simp
      rw [h, LinearMap.toMatrix'_one, tensorMatrix_one])
    (by
      rw [← tensorMatrix_mul, ← LinearMap.toMatrix'_mul]
      have h : e.toLinearMap * e.symm.toLinearMap = 1 := by ext x; simp
      rw [h, LinearMap.toMatrix'_one, tensorMatrix_one])

/-- The full polynomial action is similar to the actual tensor power of
the size-(p−1)/2 unipotent Jordan action. -/
theorem tensorNewton_intertwines (p k : ℕ) [Fact p.Prime] :
    (tensorNewtonEquiv p k).toLinearMap.comp
      ((wordTranslationMatrix p k 1).toLin' - 1) =
    ((tensorJordanActionMatrix p k).toLin' - 1).comp
      (tensorNewtonEquiv p k).toLinearMap := by
  let e := (newtonBasis p ((p-1)/2) (by omega)).equivFun
  let E := tensorMatrix (ι := Fin k × Fin 2) e.toLinearMap.toMatrix'
  have hm : E * wordTranslationMatrix p k 1 = tensorJordanActionMatrix p k * E := by
    simp only [E, wordTranslationMatrix, tensorJordanActionMatrix, ← tensorMatrix_mul]
    rw [newton_matrix_intertwines]
  have hd : E * (wordTranslationMatrix p k 1 - 1) =
      (tensorJordanActionMatrix p k - 1) * E := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hm, Matrix.mul_one, Matrix.one_mul]
  have hlin := congrArg (Matrix.toLin') hd
  change E.toLin'.comp ((wordTranslationMatrix p k 1).toLin' - 1) =
    ((tensorJordanActionMatrix p k).toLin' - 1).comp E.toLin'
  simpa only [map_sub, Matrix.toLin'_mul, Matrix.toLin'_one, Module.End.one_eq_id] using hlin

/-- Nilpotence identifies the exact quotient dimension with its kernel-minus-image formula. -/
theorem cyclicCompressionDimension_eq (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    cyclicCompressionDimension p k =
      compressionDimension ((p-1)/2) ((wordTranslationMatrix p k 1).toLin' - 1) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have hn := cyclic_difference_pow_eq_zero (Fact.out : p.Prime)
    (wordAction p k 1) (wordAction_pow_prime p k)
  have hn' : ((wordAction p k 1).toLinearMap - 1)^(2*((p-1)/2)+1) = 0 := by
    simpa only [← ha] using hn
  have he := compressionDimension_eq_quotient ((p-1)/2)
    ((wordTranslationMatrix p k 1).toLin' - 1) hn'
  have hpma : p - (p-1)/2 = (p-1)/2 + 1 := by omega
  dsimp only [cyclicCompressionDimension, MatrixCompressionSpace, Subquotient]
  rw [hpma]
  exact he.symm

/-- A precise reduction of the quantitative target to tensor Jordan blocks. -/
theorem cyclicCompressionDimension_tensorJordan (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    cyclicCompressionDimension p k =
      compressionDimension ((p-1)/2) ((tensorJordanActionMatrix p k).toLin' - 1) := by
  rw [cyclicCompressionDimension_eq p k hp]
  exact compressionDimension_similarity ((p-1)/2) (tensorNewtonEquiv p k)
    _ _ (tensorNewton_intertwines p k)

end AsymptoticSierksma
