module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Count
@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommMonoid R]

/-- Product ordered by positions, with each occurrence labeled by its rank
among the preceding occurrences of the same factor. -/
def occurrenceProduct (l : List I) (f : I→ℕ→R) : R :=
  ∏ j : Fin l.length,f (l.get j) ((l.take j.val).count (l.get j))

theorem occurrenceProduct_cons (a : I) (l : List I) (f : I→ℕ→R) :
    occurrenceProduct (a::l) f =
      f a 0 * occurrenceProduct l (fun i j=>f i (j+if i=a then 1 else 0)) := by
  unfold occurrenceProduct
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  simp only [List.get_cons_zero,Fin.val_zero,List.take_zero,List.count_nil]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [List.get_cons_succ',Fin.val_succ,List.take_succ_cons]
  change f (l.get j) ((a::l.take j.val).count (l.get j)) =
    f (l.get j) ((l.take j.val).count (l.get j)+if l.get j=a then 1 else 0)
  by_cases h : l.get j=a
  · rw [h]
    simp only [List.count_cons_self,ite_true]
  · rw [List.count_cons_of_ne (Ne.symm h),if_neg h,Nat.add_zero]

/-- The same first occurrence can be separated in the grouped product. -/
theorem groupedOccurrenceProduct_cons (a : I) (l : List I) (f : I→ℕ→R) :
    (∏ i,∏ t : Fin ((a::l).count i),f i t.val) =
      f a 0 * ∏ i,∏ t : Fin (l.count i),f i (t.val+if i=a then 1 else 0) := by
  have hleft (i : I) : (∏ t : Fin ((a::l).count i),f i t.val) =
      ∏ t∈Finset.range ((a::l).count i),f i t := Fin.prod_univ_eq_prod_range (f i) _
  have hright (i : I) : (∏ t : Fin (l.count i),f i (t.val+if i=a then 1 else 0)) =
      ∏ t∈Finset.range (l.count i),f i (t+if i=a then 1 else 0) :=
    Fin.prod_univ_eq_prod_range (fun t=>f i (t+if i=a then 1 else 0)) _
  simp_rw [hleft,hright]
  rw [← Finset.mul_prod_erase Finset.univ (fun i=>∏ t∈Finset.range ((a::l).count i),f i t)
    (Finset.mem_univ a)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i=>∏ t∈Finset.range (l.count i),f i (t+if i=a then 1 else 0)) (Finset.mem_univ a)]
  have hrest : (∏ i∈Finset.univ.erase a,∏ t∈Finset.range ((a::l).count i),f i t) =
      ∏ i∈Finset.univ.erase a,∏ t∈Finset.range (l.count i),f i (t+if i=a then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hia : i≠a := Finset.ne_of_mem_erase hi
    simp only [List.count_cons_of_ne (Ne.symm hia),if_neg hia,Nat.add_zero]
  rw [hrest,List.count_cons_self,Finset.prod_range_succ']
  simp only [ite_true]
  ac_rfl

/-- Every occurrence is used once: regrouping by its factor and occurrence
rank gives exactly the product of the separate factor products. -/
theorem occurrenceProduct_eq_grouped (l : List I) (f : I→ℕ→R) :
    occurrenceProduct l f = ∏ i,∏ t : Fin (l.count i),f i t.val := by
  induction l generalizing f with
  | nil =>
    simp only [occurrenceProduct,List.length_nil,Fin.prod_univ_zero]
    simp_rw [Fin.prod_univ_eq_prod_range]
    simp
  | cons a l ih =>
    rw [occurrenceProduct_cons,ih,groupedOccurrenceProduct_cons]

/-- Expanded form of the occurrence-rank product identity. -/
theorem prod_occurrence_rank (l : List I) (f : I→ℕ→R) :
    (∏ j : Fin l.length,f (l.get j) ((l.take j.val).count (l.get j))) =
      ∏ i,∏ t : Fin (l.count i),f i t.val := occurrenceProduct_eq_grouped l f

end AsymptoticSierksma
