module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Exponents of a polynomial in `2*k` variables, grouped into pairs,
with degree less than `(p-1)/2` in each variable. -/
abbrev WordExponent (p k : ℕ) := (Fin k × Fin 2) → Fin ((p - 1) / 2)

/-- The monomial evaluation vector at a word of `2*k` colors. -/
def wordEvaluation (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) :
    WordExponent p k → ZMod p :=
  fun e => ∏ i, x i ^ (e i).val

/-- Product of the Appendix A linear weights, one for each color pair. -/
def wordWeight (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) : ZMod p :=
  ∏ i, (x (i, 0) - x (i, 1) + 1)

/-- Matrix of the actual single-word bilinear form in the monomial basis.
The reference pairing is a sum of these matrices over increasing pairs. -/
def wordMatrix (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  fun e f => wordWeight p k x * wordEvaluation p k x e * wordEvaluation p k x f

/-- Every individual word contributes a matrix of rank at most one, uniformly
in the number of pairs and the prime. No evaluation or sample-prime oracle is used. -/
theorem wordMatrix_rank_le_one (p k : ℕ) [Fact p.Prime]
    (x : Fin k × Fin 2 → ZMod p) : (wordMatrix p k x).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le
    (fun e => wordWeight p k x * wordEvaluation p k x e) (wordEvaluation p k x)

/-- Arbitrary left and right compression cannot increase a word's rank. This
also covers conversion of the reference bilinear form to an endomorphism. -/
theorem compressed_wordMatrix_rank_le_one (p k : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] (x : Fin k × Fin 2 → ZMod p)
    (L : Matrix ι (WordExponent p k) (ZMod p))
    (R : Matrix (WordExponent p k) ι (ZMod p)) :
    (L * wordMatrix p k x * R).rank ≤ 1 := by
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (wordMatrix_rank_le_one p k x))

end AsymptoticSierksma
