module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-! Monotone vertex paths in a product of ordered simplices. A path is an
actual step word, with exactly the prescribed number of steps in each factor. -/

@[expose] public section
open scoped BigOperators

namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A full staircase path is a word in the factor labels with multiplicity `n i`. -/
abbrev StaircaseWord (n : I → ℕ) :=
  {w : Fin (∑ i, n i) → I // ∀ i, (Finset.univ.filter (fun t => w t = i)).card = n i}

/-- The position in factor `i` after `t` steps. -/
def staircasePosition {n : I → ℕ} (w : StaircaseWord n) (t : ℕ) (i : I) : ℕ :=
  (Finset.univ.filter (fun s => s.val < t ∧ w.val s = i)).card

theorem staircasePosition_le {n : I → ℕ} (w : StaircaseWord n) (t : ℕ) (i : I) :
    staircasePosition w t i ≤ n i := by
  rw [← w.property i]
  exact Finset.card_le_card (by intro s hs; simpa using (Finset.mem_filter.mp hs).2.2)

@[simp]
theorem staircasePosition_zero {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircasePosition w 0 i = 0 := by
  simp [staircasePosition]

@[simp]
theorem staircasePosition_last {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircasePosition w (∑ j, n j) i = n i := by
  simpa [staircasePosition] using w.property i

theorem staircasePosition_mono {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    Monotone (fun t => staircasePosition w t i) := by
  intro s t hst
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hst, hj.2⟩

/-- Precisely one coordinate is incremented at each step. -/
theorem staircasePosition_succ {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin (∑ i, n i)) (i : I) :
    staircasePosition w (t.val+1) i =
      staircasePosition w t.val i + if w.val t = i then 1 else 0 := by
  unfold staircasePosition
  by_cases h : w.val t = i
  · have hs : Finset.univ.filter (fun s : Fin (∑ j, n j) => s.val < t.val+1 ∧ w.val s = i) =
        insert t (Finset.univ.filter (fun s => s.val < t.val ∧ w.val s = i)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hs
        by_cases he : s = t
        · exact Or.inl he
        · exact Or.inr ⟨by have hn : s.val ≠ t.val := fun hn => he (Fin.ext hn); omega, hs.2⟩
      · rintro (rfl | hs)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hs.2⟩
    rw [hs, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · have hs : Finset.univ.filter (fun s : Fin (∑ j, n j) => s.val < t.val+1 ∧ w.val s = i) =
        Finset.univ.filter (fun s => s.val < t.val ∧ w.val s = i) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        have he : s.val ≠ t.val := by
          intro he
          exact h (by simpa only [Fin.ext he] using hs.2)
        exact ⟨by omega, hs.2⟩
      · intro hs
        exact ⟨by omega, hs.2⟩
    rw [hs, ite_eq_right h, add_zero]

/-- The coordinate sum of the vertex is its step index. -/
theorem sum_staircasePosition {n : I → ℕ} (w : StaircaseWord n)
    (t : ℕ) (ht : t ≤ ∑ i, n i) :
    ∑ i, staircasePosition w t i = t := by
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun s : Fin (∑ i, n i) => s.val < t))
    (t := Finset.univ) (f := w.val) (by simp)
  simp only [Finset.filter_filter] at hf
  unfold staircasePosition
  rw [← hf]
  exact (Fin.card_filter_val_lt).trans (Nat.min_eq_right ht)

/-- The actual product vertex at a step of a staircase path. -/
def staircaseVertex {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : (i : I) → Fin (n i+1) :=
  fun i => ⟨staircasePosition w t.val i, Nat.lt_succ_of_le (staircasePosition_le w t.val i)⟩

@[simp]
theorem staircaseVertex_zero {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircaseVertex w 0 i = 0 := by
  apply Fin.ext
  simp [staircaseVertex]

@[simp]
theorem staircaseVertex_last {n : I → ℕ} (w : StaircaseWord n) (i : I) :
    staircaseVertex w (Fin.last (∑ j, n j)) i = Fin.last (n i) := by
  apply Fin.ext
  simp [staircaseVertex]

/-- The position component of the manuscript's staircase map. -/
def staircaseImagePosition {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : Fin ((∑ i, n i)+1) :=
  ⟨∑ i, (staircaseVertex w t i).val, by
    simpa only [staircaseVertex, sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)]
      using t.isLt⟩

/-- A full staircase simplex uses every original target position exactly once. -/
@[simp]
theorem staircaseImagePosition_eq {n : I → ℕ} (w : StaircaseWord n)
    (t : Fin ((∑ i, n i)+1)) : staircaseImagePosition w t = t := by
  apply Fin.ext
  exact sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)

theorem staircaseImagePosition_bijective {n : I → ℕ} (w : StaircaseWord n) :
    Function.Bijective (staircaseImagePosition w) := by
  have h : staircaseImagePosition w = id := by
    funext t
    exact staircaseImagePosition_eq w t
  rw [h]
  exact Function.bijective_id

/-- The full vertex map: summed position and the tuple of current factor colors. -/
def staircaseImageVertex {n : I → ℕ} {C : I → Type*} (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → C i) (t : Fin ((∑ i, n i)+1)) :
    Fin ((∑ i, n i)+1) × ((i : I) → C i) :=
  (staircaseImagePosition w t, fun i => c i (staircaseVertex w t i))

/-- The minimal vertex maps to the global root, with the tuple of factor roots. -/
@[simp]
theorem staircaseImageVertex_zero {n : I → ℕ} {C : I → Type*} (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → C i) :
    staircaseImageVertex w c 0 = (0, fun i => c i 0) := by
  simp [staircaseImageVertex]

end AsymptoticSierksma
