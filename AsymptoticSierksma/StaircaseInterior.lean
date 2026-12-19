module

public import AsymptoticSierksma.StaircaseReindex

/-! Global cancellation of all interior faces in the actual finite staircase sum. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev StaircaseInteriorCut (n : I → ℕ) :=
  {d : StaircaseStepCut n // ¬OccurrencePrefix d.val.2.1 d.val.1}

instance staircaseInteriorCutFintype (n : I → ℕ) : Fintype (StaircaseInteriorCut n) := by
  classical
  infer_instance

instance staircaseSurvivingCutFintype (n : I → ℕ) : Fintype (StaircaseSurvivingCut n) := by
  classical
  infer_instance

/-- An interior face is a pair of consecutive unequal factor steps. -/
abbrev StaircaseInteriorData (n : I → ℕ) :=
  {d : List I × I × I × List I //
    d.2.1 ≠ d.2.2.1 ∧ ∀ i, (d.1 ++ d.2.1 :: d.2.2.1 :: d.2.2.2).count i = n i}

def interiorDataCut {n : I → ℕ} (d : StaircaseInteriorData n) : StaircaseInteriorCut n :=
  ⟨⟨(d.val.1 ++ [d.val.2.1], d.val.2.2.1, d.val.2.2.2),
    by simpa only [List.append_assoc, List.singleton_append] using d.property.2⟩, by
    rintro (he | ⟨pre,he⟩)
    · have hh := congrArg List.length he
      simp at hh
    · have hh := congrArg List.getLast? he
      exact d.property.1 (by simpa using hh)⟩

theorem interiorDataCut_bijective (n : I → ℕ) :
    Function.Bijective (interiorDataCut (n := n)) := by
  constructor
  · intro d e he
    have hh := congrArg (fun z : StaircaseInteriorCut n => z.val.val) he
    change (d.val.1 ++ [d.val.2.1], d.val.2.2.1, d.val.2.2.2) =
      (e.val.1 ++ [e.val.2.1], e.val.2.2.1, e.val.2.2.2) at hh
    have hpre := congrArg Prod.fst hh
    have hrev := congrArg List.reverse hpre
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq, List.reverse_inj] at hrev
    apply Subtype.ext
    exact Prod.ext hrev.2 (Prod.ext hrev.1
      (congrArg (fun x : List I × I × List I => x.2) hh))
  · intro d
    obtain h | ⟨pre,b,hpre⟩ := List.eq_nil_or_concat d.val.val.1
    · exact False.elim (d.property (Or.inl h))
    · have hne : b ≠ d.val.val.2.1 := by
        intro hb
        exact d.property (Or.inr ⟨pre, by simpa [hb] using hpre⟩)
      refine ⟨⟨(pre,b,d.val.val.2.1,d.val.val.2.2), hne, ?_⟩, ?_⟩
      · simpa only [hpre, List.concat_eq_append, List.append_assoc, List.singleton_append]
          using d.val.property
      · apply Subtype.ext
        apply Subtype.ext
        change (pre ++ [b], d.val.val.2.1, d.val.val.2.2) = d.val.val
        exact Prod.ext (by simpa only [List.concat_eq_append] using hpre.symm) rfl

def staircaseInteriorEquiv (n : I → ℕ) : StaircaseInteriorData n ≃ StaircaseInteriorCut n :=
  Equiv.ofBijective interiorDataCut (interiorDataCut_bijective n)

instance staircaseInteriorDataFintype (n : I → ℕ) : Fintype (StaircaseInteriorData n) :=
  Fintype.ofEquiv (StaircaseInteriorCut n) (staircaseInteriorEquiv n).symm

/-- Swap the two different steps adjacent to the deleted vertex. -/
def staircaseInteriorSwap {n : I → ℕ} (d : StaircaseInteriorData n) :
    StaircaseInteriorData n :=
  ⟨(d.val.1, d.val.2.2.1, d.val.2.1, d.val.2.2.2), Ne.symm d.property.1, by
    intro i
    have h := d.property.2 i
    simpa only [List.count_append, List.count_cons, add_comm, add_left_comm] using h⟩

theorem staircaseInteriorSwap_involutive {n : I → ℕ} :
    Function.Involutive (staircaseInteriorSwap (n := n)) := by
  intro d
  rfl

theorem staircaseInteriorSwap_ne {n : I → ℕ} (d : StaircaseInteriorData n) :
    staircaseInteriorSwap d ≠ d := by
  intro h
  exact d.property.1 (congrArg (fun e : StaircaseInteriorData n => e.val.2.2.1) h)

/-- A boundary contribution with its actual shuffle and deletion signs. -/
def staircaseStepBoundaryTerm {n : I → ℕ} (d : StaircaseStepCut n) :
    List (I → ℕ) →₀ ℤ :=
  staircaseListSign (d.val.1 ++ d.val.2.1 :: d.val.2.2) •
    Finsupp.single
      ((listStaircaseVertices (d.val.1 ++ d.val.2.1 :: d.val.2.2)).eraseIdx d.val.1.length)
      ((-1 : ℤ)^d.val.1.length)

theorem interiorBoundaryTerm_add_swap {n : I → ℕ} (d : StaircaseInteriorData n) :
    staircaseStepBoundaryTerm (interiorDataCut d).val +
      staircaseStepBoundaryTerm (interiorDataCut (staircaseInteriorSwap d)).val = 0 := by
  simpa only [staircaseStepBoundaryTerm, interiorDataCut, staircaseInteriorSwap,
    List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] using
      staircase_interior_face_cancellation d.val.1 d.val.2.2.2
        d.val.2.1 d.val.2.2.1 d.property.1

/-- All actual interior boundary terms vanish in the finite staircase chain. -/
theorem staircase_interior_boundary_sum (n : I → ℕ) :
    (∑ d : StaircaseInteriorCut n, staircaseStepBoundaryTerm d.val) = 0 := by
  rw [← Equiv.sum_comp (staircaseInteriorEquiv n)]
  change (∑ d : StaircaseInteriorData n, staircaseStepBoundaryTerm (interiorDataCut d).val) = 0
  apply Finset.sum_involution (fun d _ => staircaseInteriorSwap d)
  · intro d hd
    exact interiorBoundaryTerm_add_swap d
  · intro d hd hne
    exact staircaseInteriorSwap_ne d
  · simp
  · intro d hd
    exact staircaseInteriorSwap_involutive d

/-- Hence only root, terminal, and repeated-factor faces remain. -/
theorem staircase_step_boundary_eq_survivors (n : I → ℕ) :
    (∑ d : StaircaseStepCut n, staircaseStepBoundaryTerm d) =
      ∑ d : StaircaseSurvivingCut n, staircaseStepBoundaryTerm d.val := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun d : StaircaseStepCut n => OccurrencePrefix d.val.2.1 d.val.1)
    staircaseStepBoundaryTerm
  rw [staircase_interior_boundary_sum, add_zero] at h
  exact h.symm

end AsymptoticSierksma
