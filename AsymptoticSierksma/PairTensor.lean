module

public import AsymptoticSierksma.WordRank
public import AsymptoticSierksma.TensorSum

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Matrix of one pair's weighted evaluation in the ordinary monomial basis. -/
def pairWordMatrix (p : ℕ) (x y : ZMod p) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  fun e f => (x-y+1) * (x^e.1.val * y^e.2.val) * (x^f.1.val * y^f.2.val)

/-- Reference matrix, summed over the actual increasing residue pairs. -/
def pairReferenceMatrix (p : ℕ) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  ∑ x : Fin p, ∑ y : Fin p,
    if x.val < y.val then pairWordMatrix p x.val y.val else 0

/-- A word form is exactly the product of its consecutive pair forms. -/
theorem wordMatrix_eq_product (p k : ℕ)
    (w : Fin k × Fin 2 → ZMod p) (e f : WordExponent p k) :
    wordMatrix p k w e f =
      ∏ i : Fin k, pairWordMatrix p (w (i,0)) (w (i,1))
        (e (i,0), e (i,1)) (f (i,0), f (i,1)) := by
  simp only [wordMatrix, wordWeight, wordEvaluation, pairWordMatrix,
    Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

end AsymptoticSierksma
