module

public import AsymptoticSierksma.StaircaseSurvivors

/-! The equivalent list presentation of the finite staircase words. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Lists with exactly the prescribed multiplicities; their length follows. -/
abbrev StaircaseList (n : I → ℕ) := {l : List I // ∀ i, l.count i = n i}

theorem staircaseList_length {n : I → ℕ} (l : StaircaseList n) :
    l.val.length = ∑ i, n i := by
  have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (l.val : Multiset I))
    (by simp)
  simpa only [Multiset.coe_count, Multiset.coe_card, l.property] using h.symm

theorem count_ofFn_word {N : ℕ} (w : Fin N → I) (i : I) :
    (List.ofFn w).count i = (Finset.univ.filter (fun t => w t = i)).card := by
  simpa using (Fin.card_filter_univ_eq_vector_get_eq_count i (List.Vector.ofFn w)).symm

/-- This is an actual equivalence with the step-word definition used for the count. -/
def staircaseListEquiv (n : I → ℕ) : StaircaseList n ≃ StaircaseWord n where
  toFun l := ⟨List.Vector.get (⟨l.val, staircaseList_length l⟩ : List.Vector I (∑ i, n i)),
    fun i => (Fin.card_filter_univ_eq_vector_get_eq_count i
      (⟨l.val, staircaseList_length l⟩ : List.Vector I (∑ i, n i))).trans (l.property i)⟩
  invFun w := ⟨List.ofFn w.val, fun i => (count_ofFn_word w.val i).trans (w.property i)⟩
  left_inv l := by
    apply Subtype.ext
    change List.ofFn (List.Vector.get (⟨l.val, staircaseList_length l⟩ :
      List.Vector I (∑ i, n i))) = l.val
    simpa only [List.Vector.toList_ofFn, List.Vector.toList_mk] using congrArg List.Vector.toList
      (List.Vector.ofFn_get (⟨l.val, staircaseList_length l⟩ : List.Vector I (∑ i, n i)))
  right_inv w := by
    apply Subtype.ext
    funext t
    change List.Vector.get (⟨List.ofFn w.val, by simp⟩ : List.Vector I (∑ i, n i)) t = w.val t
    rw [show (⟨List.ofFn w.val, by simp⟩ : List.Vector I (∑ i, n i)) =
        List.Vector.ofFn w.val from Subtype.ext (List.Vector.toList_ofFn w.val).symm]
    exact List.Vector.get_ofFn w.val t

instance staircaseListFintype (n : I → ℕ) : Fintype (StaircaseList n) :=
  Fintype.ofEquiv (StaircaseWord n) (staircaseListEquiv n).symm

theorem card_staircaseList (n : I → ℕ) :
    Fintype.card (StaircaseList n) = Nat.multinomial Finset.univ n := by
  rw [Fintype.card_congr (staircaseListEquiv n), card_staircaseWord]

theorem take_ofFn_word {N : ℕ} (w : Fin N → I) (t : ℕ) (ht : t ≤ N) :
    (List.ofFn w).take t = List.ofFn (fun s : Fin t => w ⟨s.val, lt_of_lt_of_le s.isLt ht⟩) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left ht]
  · intro i hi hi'
    simp

/-- Prefix counts in the list and finite-function presentations agree. -/
theorem count_take_ofFn_word {N : ℕ} (w : Fin N → I) (t : ℕ) (ht : t ≤ N) (i : I) :
    ((List.ofFn w).take t).count i =
      (Finset.univ.filter (fun s : Fin N => s.val < t ∧ w s = i)).card := by
  rw [take_ofFn_word w t ht, count_ofFn_word]
  apply Finset.card_bij (fun s _ => ⟨s.val, lt_of_lt_of_le s.isLt ht⟩)
  · intro s hs
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      And.intro s.isLt (Finset.mem_filter.mp hs).2
  · intro s hs u hu he
    exact Fin.ext (congrArg (fun x : Fin N => x.val) he)
  · intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    exact ⟨⟨s.val, hs'.1⟩, by simpa using hs'.2, Fin.ext rfl⟩

/-- The lattice vertices used in cancellation are exactly the finite path vertices. -/
theorem listStaircaseVertices_ofFn {n : I → ℕ} (w : StaircaseWord n) :
    listStaircaseVertices (List.ofFn w.val) =
      List.ofFn (fun t : Fin ((∑ i, n i)+1) => fun i => (staircaseVertex w t i).val) := by
  apply List.ext_getElem
  · simp
  · intro t ht ht'
    rw [List.getElem_ofFn]
    funext i
    have htN : t ≤ ∑ j, n j := by
      have ht'' : t < (∑ j, n j)+1 := by simpa using ht'
      omega
    rw [getElem_listStaircaseVertices _ t (by simpa using htN) i,
      count_take_ofFn_word w.val t htN]
    rfl

end AsymptoticSierksma
