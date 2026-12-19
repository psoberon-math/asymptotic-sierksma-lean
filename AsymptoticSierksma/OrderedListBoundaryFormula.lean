module
public import AsymptoticSierksma.OrderedListChains
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The recursive integral list boundary is exactly the signed deletion sum. -/
theorem orderedListBoundaryWord_ofFn {V : Type*} (n : ℕ) (w : Fin (n+1) → V) :
    orderedListBoundaryWord (List.ofFn w) =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
        Finsupp.single (List.ofFn (fun j : Fin n => w (i.succAbove j))) 1 := by
  induction n with
  | zero => simp [List.ofFn_succ,orderedListBoundaryWord]
  | succ n ih =>
    rw [List.ofFn_succ,orderedListBoundaryWord,ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.zero_succAbove,
      map_sum,map_smul]
    have he (i : Fin (n+1)) :
        List.ofFn (fun j : Fin (n+1) => w (i.succ.succAbove j)) =
          w 0 :: List.ofFn (fun j : Fin n => w (i.succAbove j).succ) := by
      rw [List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]
    simp_rw [he,orderedListCone_single,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    rw [Finset.sum_neg_distrib]
    exact sub_eq_add_neg _ _

/-- Evaluation of an arbitrary scalar list cochain on the genuine integral
boundary agrees with the finite signed face formula. -/
theorem eval_orderedListBoundaryWord_ofFn {V F : Type*} [CommRing F]
    (φ : List V → F) (n : ℕ) (w : Fin (n+1) → V) :
    Finsupp.linearCombination ℤ φ (orderedListBoundaryWord (List.ofFn w)) =
      ∑ i : Fin (n+1), (-1 : F)^i.val * φ (List.ofFn (fun j : Fin n => w (i.succAbove j))) := by
  rw [orderedListBoundaryWord_ofFn,map_sum]
  simp only [map_smul,Finsupp.linearCombination_single,one_smul,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

end AsymptoticSierksma
