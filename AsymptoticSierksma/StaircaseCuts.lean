module

public import AsymptoticSierksma.StaircaseCancellation
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Canonical cuts immediately after a prescribed occurrence of one factor.
These cuts index the surviving faces in the staircase boundary. -/

@[expose] public section
namespace AsymptoticSierksma

variable {I : Type*} [DecidableEq I]

/-- Cut a word just after its `j`th occurrence of `a`; the zeroth cut is the root.
If there are too few occurrences, the cut is at the end. -/
def splitAfterOccurrence (a : I) : ℕ → List I → List I × List I
  | 0, l => ([], l)
  | _+1, [] => ([], [])
  | j+1, b :: l =>
      let r := splitAfterOccurrence a (if b = a then j else j+1) l
      (b :: r.1, r.2)

theorem splitAfterOccurrence_append (a : I) (j : ℕ) (l : List I) :
    (splitAfterOccurrence a j l).1 ++ (splitAfterOccurrence a j l).2 = l := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons b l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [splitAfterOccurrence, List.cons_append] using
        congrArg (b :: ·) (ih (if b=a then j else j+1))

theorem splitAfterOccurrence_count (a : I) (j : ℕ) (l : List I) :
    (splitAfterOccurrence a j l).1.count a = min j (l.count a) := by
  induction l generalizing j with
  | nil => cases j <;> simp [splitAfterOccurrence]
  | cons b l ih =>
    cases j with
    | zero => simp [splitAfterOccurrence]
    | succ j =>
      by_cases h : b = a
      · subst b
        simp [splitAfterOccurrence, ih, Nat.add_min_add_right]
      · simp [splitAfterOccurrence, h, ih]

/-- A permissible cut is either at the beginning or immediately after the label `a`. -/
def OccurrencePrefix (a : I) (l : List I) : Prop :=
  l = [] ∨ ∃ pre, l = pre ++ [a]

omit [DecidableEq I] in
theorem occurrencePrefix_cons_iff (a b : I) (l : List I) :
    OccurrencePrefix a (b :: l) ↔
      (l = [] ∧ b = a) ∨ (l ≠ [] ∧ OccurrencePrefix a l) := by
  cases l with
  | nil =>
    simp only [OccurrencePrefix, List.cons_ne_nil,
      false_or, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨pre, h⟩
      have hp : pre = [] := by
        apply List.eq_nil_of_length_eq_zero
        have hh := congrArg List.length h
        simp only [List.length_cons, List.length_nil, List.length_append] at hh
        omega
      simpa [hp] using h
    · rintro rfl
      exact ⟨[], rfl⟩
  | cons c l =>
    constructor
    · rintro (h | ⟨pre, h⟩)
      · cases h
      · cases pre with
        | nil => simp at h
        | cons d pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨by simp, Or.inr ⟨pre, h.2⟩⟩
    · rintro (h | ⟨hne, h⟩)
      · cases h.1
      · rcases h with h | ⟨pre,h⟩
        · cases h
        · exact Or.inr ⟨b :: pre, by simp [h]⟩

theorem occurrencePrefix_count_pos {a : I} {l : List I}
    (hl : OccurrencePrefix a l) (hne : l ≠ []) : 0 < l.count a := by
  rcases hl with rfl | ⟨pre, rfl⟩
  · exact False.elim (hne rfl)
  · simp

theorem splitAfterOccurrence_prefix (a : I) (j : ℕ) (l : List I)
    (hj : j ≤ l.count a) : OccurrencePrefix a (splitAfterOccurrence a j l).1 := by
  induction l generalizing j with
  | nil => have : j = 0 := by simpa using hj
           subst j
           exact Or.inl rfl
  | cons b l ih =>
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      by_cases h : b = a
      · subst b
        have hj' : j ≤ l.count a := by simpa using hj
        simp only [splitAfterOccurrence, ite_true]
        have hp := ih j hj'
        rcases hp with hz | ⟨pre, hp⟩
        · exact Or.inr ⟨[], by simp [hz]⟩
        · exact Or.inr ⟨a :: pre, by simp [hp]⟩
      · have hj' : j+1 ≤ l.count a := by simpa [List.count_cons, h] using hj
        simp only [splitAfterOccurrence, ite_eq_right h]
        have hp := ih (j+1) hj'
        rcases hp with hz | ⟨pre,hp⟩
        · have hc := splitAfterOccurrence_count a (j+1) l
          simp only [hz, List.count_nil, Nat.min_eq_left hj'] at hc
          omega
        · exact Or.inr ⟨b :: pre, by simp [hp]⟩

/-- A permissible cut is recovered uniquely from its occurrence number. -/
theorem splitAfterOccurrence_of_prefix (a : I) (pre post : List I)
    (hp : OccurrencePrefix a pre) :
    splitAfterOccurrence a (pre.count a) (pre ++ post) = (pre, post) := by
  induction pre with
  | nil => simp [splitAfterOccurrence]
  | cons b pre ih =>
    rcases (occurrencePrefix_cons_iff a b pre).mp hp with ⟨rfl, rfl⟩ | ⟨hne,hp⟩
    · simp [splitAfterOccurrence]
    · have hc : 0 < pre.count a := occurrencePrefix_count_pos hp hne
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
      have ih' := ih hp
      by_cases h : b = a
      · subst b
        simp only [List.count_cons_self, List.cons_append, splitAfterOccurrence,
          ite_true, ih']
      · simp only [List.count_cons, beq_iff_eq, h, ite_false, add_zero,
          List.cons_append, hj, splitAfterOccurrence]
        simpa only [hj] using congrArg (fun r : List I × List I => (b :: r.1, r.2)) ih'

/-- All root/interior cuts of a word immediately after an occurrence of one factor. -/
abbrev OccurrenceCut (a : I) (l : List I) :=
  {r : List I × List I // r.1 ++ r.2 = l ∧ OccurrencePrefix a r.1}

/-- The canonical cut bijection: `j` records the omitted factor vertex. -/
def occurrenceCutEquiv (a : I) (l : List I) :
    OccurrenceCut a l ≃ Fin (l.count a+1) where
  toFun r := ⟨r.val.1.count a, by
    have h := congrArg (List.count a) r.property.1
    simp only [List.count_append] at h
    omega⟩
  invFun j := ⟨splitAfterOccurrence a j.val l, splitAfterOccurrence_append a j.val l,
    splitAfterOccurrence_prefix a j.val l (Nat.le_of_lt_succ j.isLt)⟩
  left_inv r := by
    apply Subtype.ext
    change splitAfterOccurrence a (r.val.1.count a) l = r.val
    exact (congrArg (splitAfterOccurrence a (r.val.1.count a)) r.property.1).symm.trans
      (splitAfterOccurrence_of_prefix a r.val.1 r.val.2 r.property.2)
  right_inv j := by
    apply Fin.ext
    exact (splitAfterOccurrence_count a j.val l).trans
      (Nat.min_eq_left (Nat.le_of_lt_succ j.isLt))

@[simp]
theorem occurrenceCutEquiv_val (a : I) (l : List I) (r : OccurrenceCut a l) :
    (occurrenceCutEquiv a l r).val = r.val.1.count a := rfl

noncomputable instance occurrenceCutFintype (a : I) (l : List I) :
    Fintype (OccurrenceCut a l) :=
  Fintype.ofEquiv (Fin (l.count a+1)) (occurrenceCutEquiv a l).symm

/-- Add the terminal face to the root/interior cuts. -/
abbrev SurvivorCut (a : I) (l : List I) := Option (OccurrenceCut a l)

/-- Every omitted factor vertex has exactly one surviving staircase face. -/
def survivorCutEquiv (a : I) (l : List I) :
    SurvivorCut a l ≃ Fin (l.count a+2) :=
  (Equiv.optionCongr (occurrenceCutEquiv a l)).trans
    (finSuccEquiv' (Fin.last (l.count a+1))).symm

@[simp]
theorem survivorCutEquiv_none (a : I) (l : List I) :
    survivorCutEquiv a l none = Fin.last (l.count a+1) := by
  simp [survivorCutEquiv]

@[simp]
theorem survivorCutEquiv_some (a : I) (l : List I) (r : OccurrenceCut a l) :
    survivorCutEquiv a l (some r) = (occurrenceCutEquiv a l r).castSucc := by
  simp [survivorCutEquiv]

end AsymptoticSierksma
