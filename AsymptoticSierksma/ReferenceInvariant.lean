module

public import AsymptoticSierksma.ReferenceAssembly
public import AsymptoticSierksma.PairingMatrix
public import AsymptoticSierksma.CutInvariance
public import AsymptoticSierksma.WordTranslation

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The actual pair reference matrix is unchanged when both colors are shifted
by one. This is the cut-invariance calculation, in monomial coordinates. -/
theorem pairReferenceMatrix_shift_one (p : ℕ) [Fact p.Prime] :
    (∑ x : Fin p, ∑ y : Fin p,
      if x.val < y.val then pairWordMatrix p (x.val + 1) (y.val + 1) else 0) =
      pairReferenceMatrix p := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, pairWordMatrix,
    pairReferenceMatrix]
  have h := pairing_cut_invariance p (Pi.single e 1) (Pi.single f 1)
  simp only [pairing, evalBox_single] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring


/-- Reindex an increasing-pair field sum using the natural residue representatives. -/
theorem sum_increasing_pair_field_eq_fin (p : ℕ) [NeZero p]
    (g : ZMod p → ZMod p → ZMod p) :
    (∑ x : ZMod p, ∑ y : ZMod p, if x.val < y.val then g x y else 0) =
      ∑ x : Fin p, ∑ y : Fin p, if x.val < y.val then g x.val y.val else 0 := by
  let f : ZMod p → ZMod p → ZMod p := fun x y =>
    if x.val < y.val then g x y else 0
  have h : (∑ x : Fin p, ∑ y : Fin p, f x.val y.val) = ∑ x : ZMod p, ∑ y : ZMod p, f x y := by
    rw [sum_fin_eq_sum_zmod p (fun x => ∑ y : Fin p, f x y.val)]
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_fin_eq_sum_zmod p (f x)
  rw [← h]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

/-- The cut-invariance identity using field-valued colors. -/
theorem pairReferenceMatrix_shift_one_field (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, ∑ y : ZMod p,
      if x.val < y.val then pairWordMatrix p (x+1) (y+1) else 0) =
      pairReferenceMatrix p := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
  rw [sum_increasing_pair_field_eq_fin p (fun x y => pairWordMatrix p (x+1) (y+1) e f)]
  simpa only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply] using
    congrArg (fun A => A e f) (pairReferenceMatrix_shift_one p)

/-- Simultaneously shifting every color preserves the actual reference sum. -/
theorem wordReferenceMatrix_shift_one (p k : ℕ) [Fact p.Prime] :
    (∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordMatrix p k (fun i => w i + 1) else 0) = wordReferenceMatrix p k := by
  ext e f
  simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, wordMatrix_eq_product]
  rw [sum_increasing_words_product p k (fun i x y =>
    pairWordMatrix p (x+1) (y+1) (e (i,0),e (i,1)) (f (i,0),f (i,1))),
    wordReferenceMatrix_apply]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply] using
    congrArg (fun A => A (e (i,0),e (i,1)) (f (i,0),f (i,1)))
      (pairReferenceMatrix_shift_one_field p)

/-- The actual reference form is invariant under the actual polynomial
translation action; after normalization, word translation is conjugation. -/
theorem wordReferenceMatrix_invariant (p k : ℕ) [Fact p.Prime] :
    (wordTranslationMatrix p k 1).transpose * wordReferenceMatrix p k *
      wordTranslationMatrix p k 1 = wordReferenceMatrix p k := by
  calc
    _ = ∑ w : Fin k × Fin 2 → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
          wordMatrix p k (fun i => w i + 1) else 0 := by
      simp only [wordReferenceMatrix, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs with h
      · exact (wordMatrix_translate p k 1 w).symm
      · simp
    _ = wordReferenceMatrix p k := wordReferenceMatrix_shift_one p k

end AsymptoticSierksma
