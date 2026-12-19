module

public import AsymptoticSierksma.StaircaseList

/-! Exact reindexing of staircase boundary terms by decompositions of words. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- A distinguished step of a word, with the word before and after it. -/
abbrev PointedWordCut (l : List I) :=
  {d : List I × I × List I // d.1 ++ d.2.1 :: d.2.2 = l}

/-- Distinguished steps and indices are the same finite data. -/
def pointedWordCutEquiv (l : List I) : PointedWordCut l ≃ Fin l.length where
  toFun d := ⟨d.val.1.length, by
    have h := congrArg List.length d.property
    simp only [List.length_append, List.length_cons] at h
    omega⟩
  invFun t := ⟨(l.take t.val, l[t.val], l.drop (t.val+1)), by
    rw [← List.drop_eq_getElem_cons t.isLt, List.take_append_drop]⟩
  left_inv d := by
    rcases d with ⟨⟨pre,a,post⟩,hd⟩
    subst l
    apply Subtype.ext
    simp
  right_inv t := by
    apply Fin.ext
    exact (List.length_take).trans (Nat.min_eq_left t.isLt.le)

instance pointedWordCutFintype (l : List I) : Fintype (PointedWordCut l) :=
  Fintype.ofEquiv (Fin l.length) (pointedWordCutEquiv l).symm

@[simp]
theorem pointedWordCutEquiv_val (l : List I) (d : PointedWordCut l) :
    (pointedWordCutEquiv l d).val = d.val.1.length := rfl

/-- A deleted vertex is either just before a distinguished step or the terminal vertex. -/
def boundaryWordCutEquiv (l : List I) :
    Option (PointedWordCut l) ≃ Fin (l.length+1) :=
  (Equiv.optionCongr (pointedWordCutEquiv l)).trans
    (finSuccEquiv' (Fin.last l.length)).symm

@[simp]
theorem boundaryWordCutEquiv_none (l : List I) :
    boundaryWordCutEquiv l none = Fin.last l.length := by simp [boundaryWordCutEquiv]

@[simp]
theorem boundaryWordCutEquiv_some (l : List I) (d : PointedWordCut l) :
    boundaryWordCutEquiv l (some d) = (pointedWordCutEquiv l d).castSucc := by
  simp [boundaryWordCutEquiv]

variable [Fintype I]

/-- Distinguished steps in all words with given multiplicities. -/
abbrev StaircaseStepCut (n : I → ℕ) :=
  {d : List I × I × List I // ∀ i, (d.1 ++ d.2.1 :: d.2.2).count i = n i}

/-- Reindex the sum over a word and one step by the actual three pieces of that word. -/
def staircaseStepCutEquiv (n : I → ℕ) :
    (Σ l : StaircaseList n, PointedWordCut l.val) ≃ StaircaseStepCut n where
  toFun x := ⟨x.2.val, by simpa only [x.2.property] using x.1.property⟩
  invFun d := ⟨⟨d.val.1 ++ d.val.2.1 :: d.val.2.2, d.property⟩, ⟨d.val, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨l,hl⟩,⟨d,hd⟩⟩
    change d.1 ++ d.2.1 :: d.2.2 = l at hd
    subst l
    rfl
  right_inv d := rfl

instance staircaseStepCutFintype (n : I → ℕ) : Fintype (StaircaseStepCut n) :=
  Fintype.ofEquiv (Σ l : StaircaseList n, PointedWordCut l.val) (staircaseStepCutEquiv n)

/-- Surviving nonterminal faces are exactly cuts at the root or immediately after the same factor. -/
abbrev StaircaseSurvivingCut (n : I → ℕ) :=
  {d : StaircaseStepCut n // OccurrencePrefix d.val.2.1 d.val.1}

/-- After removing the distinguished step, the multiplicity in that factor decreases by one. -/
theorem staircaseStepCut_remove_count {n : I → ℕ} (d : StaircaseStepCut n) (i : I) :
    (d.val.1 ++ d.val.2.2).count i =
      if i = d.val.2.1 then n i-1 else n i := by
  have h := d.property i
  simp only [List.count_append, List.count_cons, beq_iff_eq] at h ⊢
  by_cases hi : i = d.val.2.1
  · simp only [hi, ite_true] at h ⊢
    omega
  · simp only [hi, Ne.symm hi, ite_false] at h ⊢
    omega

theorem staircaseStepCut_factor_pos {n : I → ℕ} (d : StaircaseStepCut n) :
    0 < n d.val.2.1 := by
  have h := d.property d.val.2.1
  simp only [List.count_append, List.count_cons_self] at h
  omega

/-- Exact survivor reindexing: choose the deficient factor, a shorter word,
and the factor vertex omitted by the root/interior occurrence cut. -/
def staircaseSurvivingCutEquiv (n : I → ℕ) :
    StaircaseSurvivingCut n ≃
      (Σ a : {i : I // 0 < n i},
        Σ l : StaircaseList (Function.update n a.val (n a.val-1)), OccurrenceCut a.val l.val) where
  toFun d :=
    ⟨⟨d.val.val.2.1, staircaseStepCut_factor_pos d.val⟩,
      ⟨d.val.val.1 ++ d.val.val.2.2, fun i => by
        by_cases hi : i = d.val.val.2.1
        · simpa [hi] using staircaseStepCut_remove_count d.val i
        · simpa [Function.update_of_ne hi, hi] using staircaseStepCut_remove_count d.val i⟩,
      ⟨(d.val.val.1, d.val.val.2.2), rfl, d.property⟩⟩
  invFun x := ⟨⟨(x.2.2.val.1, x.1.val, x.2.2.val.2), fun i => by
    have hc := x.2.1.property i
    have he := congrArg (List.count i) x.2.2.property.1
    simp only [List.count_append] at he
    simp only [List.count_append, List.count_cons, beq_iff_eq]
    by_cases hi : i = x.1.val
    · subst i
      simp only [Function.update_self] at hc
      simp only [ite_true]
      have hpos := x.1.property
      omega
    · simp only [Function.update_of_ne hi] at hc
      simp only [Ne.symm hi, ite_false, add_zero]
      omega⟩, x.2.2.property.2⟩
  left_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨⟨a,ha⟩,⟨l,hl⟩,⟨⟨pre,post⟩,he,hp⟩⟩
    change pre ++ post = l at he
    subst l
    rfl

end AsymptoticSierksma
