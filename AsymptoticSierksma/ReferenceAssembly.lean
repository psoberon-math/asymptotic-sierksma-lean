module

public import AsymptoticSierksma.PairTensor
public import AsymptoticSierksma.PairingMatrix
public import AsymptoticSierksma.CutInvariance

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- Group colors into their consecutive pairs. -/
def pairWordEquiv (K : Type*) (k : ℕ) :
    (Fin k × Fin 2 → K) ≃ (Fin k → K × K) where
  toFun w i := (w (i,0), w (i,1))
  invFun w i := ![(w i.1).1, (w i.1).2] i.2
  left_inv w := by funext i; rcases i with ⟨i,j⟩; fin_cases j <;> rfl
  right_inv w := by funext i; rfl

/-- Finite distributivity over all words, including the increasing-pair filter. -/
theorem sum_increasing_words_product (p k : ℕ) [NeZero p]
    (g : Fin k → ZMod p → ZMod p → ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        ∏ i, g i (w (i,0)) (w (i,1)) else 0) =
      ∏ i : Fin k, ∑ x : ZMod p, ∑ y : ZMod p,
        if x.val < y.val then g i x y else 0 := by
  classical
  have hprod (w : Fin k × Fin 2 → ZMod p) :
      (if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        ∏ i, g i (w (i,0)) (w (i,1)) else 0) =
      ∏ i, if (w (i,0)).val < (w (i,1)).val then g i (w (i,0)) (w (i,1)) else 0 := by
    simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  simp_rw [hprod]
  rw [Fintype.sum_equiv (pairWordEquiv (ZMod p) k)
    (fun w => ∏ i, if (w (i,0)).val < (w (i,1)).val then g i (w (i,0)) (w (i,1)) else 0)
    (fun w => ∏ i, if (w i).1.val < (w i).2.val then g i (w i).1 (w i).2 else 0)
    (fun w => rfl)]
  rw [← Fintype.prod_sum (fun (i : Fin k) (xy : ZMod p × ZMod p) =>
    if xy.1.val < xy.2.val then g i xy.1 xy.2 else 0)]
  apply Finset.prod_congr rfl
  intro i hi
  exact Fintype.sum_prod_type _

/-- The sum over increasing pairs can equivalently use field-valued colors. -/
theorem pairReferenceMatrix_field_sum (p : ℕ) [NeZero p] :
    pairReferenceMatrix p =
      ∑ x : ZMod p, ∑ y : ZMod p,
        if x.val < y.val then pairWordMatrix p x y else 0 := by
  ext e f
  simp only [pairReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
  let g : ZMod p → ZMod p → ZMod p := fun x y =>
    if x.val < y.val then pairWordMatrix p x y e f else 0
  have h : (∑ x : Fin p, ∑ y : Fin p, g x.val y.val) = ∑ x : ZMod p, ∑ y : ZMod p, g x y := by
    rw [sum_fin_eq_sum_zmod p (fun x => ∑ y : Fin p, g x y.val)]
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_fin_eq_sum_zmod p (g x)
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [g, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

/-- The reference pair matrix is exactly the already-certified Gram matrix. -/
theorem pairReferenceMatrix_eq_pairingMatrix (p : ℕ) :
    pairReferenceMatrix p = pairingMatrix p := by
  ext e f
  simp only [pairReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    pairWordMatrix, pairingMatrix_apply]

/-- The actual reference matrix: sum over all words increasing in every pair. -/
def wordReferenceMatrix (p k : ℕ) [NeZero p] :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  ∑ w : Fin k × Fin 2 → ZMod p,
    if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then wordMatrix p k w else 0

/-- Factorization of the actual reference matrix in the pair monomial basis. -/
theorem wordReferenceMatrix_apply (p k : ℕ) [NeZero p] (e f : WordExponent p k) :
    wordReferenceMatrix p k e f =
      ∏ i : Fin k, pairReferenceMatrix p (e (i,0),e (i,1)) (f (i,0),f (i,1)) := by
  simp only [wordReferenceMatrix, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    wordMatrix_eq_product]
  rw [sum_increasing_words_product p k (fun i x y =>
    pairWordMatrix p x y (e (i,0),e (i,1)) (f (i,0),f (i,1)))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pairReferenceMatrix_field_sum]
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]

/-- The reference is the tensor power of the pair Gram matrix, after grouping
monomial exponents into pairs. -/
theorem wordReferenceMatrix_eq_tensor (p k : ℕ) [NeZero p] :
    wordReferenceMatrix p k =
      (tensorMatrix (ι := Fin k) (pairReferenceMatrix p)).submatrix
        (pairExponentEquiv ((p-1)/2) k) (pairExponentEquiv ((p-1)/2) k) := by
  ext e f
  exact wordReferenceMatrix_apply p k e f

/-- Nonsingularity of the actual reference in every even number of variables. -/
theorem wordReferenceMatrix_isUnit (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsUnit (wordReferenceMatrix p k) := by
  rw [wordReferenceMatrix_eq_tensor, pairReferenceMatrix_eq_pairingMatrix]
  have hu := tensorMatrix_isUnit (ι := Fin k) (pairingMatrix p) (pairingMatrix_isUnit p hp)
  exact hu.map (Matrix.reindexRingEquiv (ZMod p) (pairExponentEquiv ((p-1)/2) k).symm).toMonoidHom

end AsymptoticSierksma
