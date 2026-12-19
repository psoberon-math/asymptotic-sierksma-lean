module

public import AsymptoticSierksma.StaircaseInterior
public import AsymptoticSierksma.StaircaseTerminal

/-! The complete signed boundary calculation for staircase lattice chains. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- One signed face of a staircase path. -/
def staircaseBoundaryContribution (l : List I) (t : ℕ) : List (I → ℕ) →₀ ℤ :=
  staircaseListSign l • Finsupp.single ((listStaircaseVertices l).eraseIdx t) ((-1 : ℤ)^t)

/-- The actual boundary, summing every deleted vertex of every full path. -/
def staircaseBoundarySum (n : I → ℕ) : List (I → ℕ) →₀ ℤ :=
  ∑ l : StaircaseList n, ∑ t : Fin (l.val.length+1), staircaseBoundaryContribution l.val t.val

theorem staircaseBoundarySum_split (n : I → ℕ) :
    staircaseBoundarySum n =
      (∑ d : StaircaseStepCut n, staircaseStepBoundaryTerm d) +
      ∑ l : StaircaseList n, staircaseBoundaryContribution l.val l.val.length := by
  have hsplit (l : StaircaseList n) :
      (∑ t : Fin (l.val.length+1), staircaseBoundaryContribution l.val t.val) =
        (∑ d : PointedWordCut l.val, staircaseBoundaryContribution l.val d.val.1.length) +
        staircaseBoundaryContribution l.val l.val.length := by
    rw [← Equiv.sum_comp (boundaryWordCutEquiv l.val)]
    simp only [Fintype.sum_option, boundaryWordCutEquiv_none, boundaryWordCutEquiv_some,
      Fin.val_last, Fin.val_castSucc, pointedWordCutEquiv_val, add_comm]
  have hstep : (∑ l : StaircaseList n, ∑ d : PointedWordCut l.val,
      staircaseBoundaryContribution l.val d.val.1.length) =
      ∑ d : StaircaseStepCut n, staircaseStepBoundaryTerm d := by
    have he := Fintype.sum_equiv (staircaseStepCutEquiv n)
      (fun x => staircaseBoundaryContribution x.1.val x.2.val.1.length)
      staircaseStepBoundaryTerm (by
        intro x
        change staircaseBoundaryContribution x.1.val x.2.val.1.length =
          staircaseBoundaryContribution (x.2.val.1 ++ x.2.val.2.1 :: x.2.val.2.2) x.2.val.1.length
        rw [x.2.property])
    simpa only [Fintype.sum_sigma] using he
  simp only [staircaseBoundarySum, hsplit, Finset.sum_add_distrib, hstep]

theorem staircaseBoundarySum_survivors (n : I → ℕ) (hN : 0 < ∑ i, n i) :
    staircaseBoundarySum n =
      ∑ a : {i : I // 0 < n i},
        ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
          ∑ r : SurvivorCut a.val l.val,
            staircaseBoundaryContribution (survivorWord a.val l.val r)
              (survivorVertex a.val l.val r) := by
  classical
  rw [staircaseBoundarySum_split, staircase_step_boundary_eq_survivors]
  have hs : (∑ d : StaircaseSurvivingCut n, staircaseStepBoundaryTerm d.val) =
      ∑ a : {i : I // 0 < n i},
        ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
          ∑ r : OccurrenceCut a.val l.val,
            staircaseBoundaryContribution (survivorWord a.val l.val (some r))
              (survivorVertex a.val l.val (some r)) := by
    have he := Fintype.sum_equiv (staircaseSurvivingCutEquiv n)
      (fun d => staircaseStepBoundaryTerm d.val)
      (fun x => staircaseBoundaryContribution (survivorWord x.1.val x.2.1.val (some x.2.2))
        (survivorVertex x.1.val x.2.1.val (some x.2.2))) (fun d => rfl)
    simpa only [Fintype.sum_sigma] using he
  rw [hs, sum_staircase_terminal n hN]
  simp only [Fintype.sum_option, Finset.sum_add_distrib, survivorWord, survivorVertex,
    staircaseTerminalAppend, List.length_append, List.length_singleton]
  abel

/-- Evaluation of any surviving face gives the exact product orientation. -/
theorem staircaseBoundaryContribution_survivor (a : I) (l : List I) (r : SurvivorCut a l) :
    staircaseBoundaryContribution (survivorWord a l r) (survivorVertex a l r) =
      Finsupp.single
        ((listStaircaseVertices l).map (skipCoordinate a (survivorCutEquiv a l r).val))
        ((-1 : ℤ)^((survivorWord a l r).countP (fun b => decide (b<a)) +
          (survivorCutEquiv a l r).val) * staircaseListSign l) := by
  rw [staircaseBoundaryContribution, survivorWord_face, Finsupp.smul_single, smul_eq_mul,
    survivorWord_sign]

theorem staircase_countP_lt (l : List I) (a : I) :
    l.countP (fun b => decide (b<a)) =
      ∑ i ∈ Finset.univ.filter (fun i => i<a), l.count i := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.countP_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    simp

/-- The signed contribution from a face in one factor of the product. -/
def staircaseFactorFaceContribution (n : I → ℕ) (a : I) (l : List I) (j : ℕ) :
    List (I → ℕ) →₀ ℤ :=
  Finsupp.single ((listStaircaseVertices l).map (skipCoordinate a j))
    ((-1 : ℤ)^((∑ i ∈ Finset.univ.filter (fun i => i<a), n i)+j) * staircaseListSign l)

/-- The full staircase boundary is the signed subdivision of the product boundary.
This equality includes every path, every face, both endpoints, and all factor signs. -/
theorem staircase_lattice_boundary (n : I → ℕ) (hN : 0 < ∑ i, n i) :
    staircaseBoundarySum n =
      ∑ a : {i : I // 0 < n i},
        ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
          ∑ j : Fin (l.val.count a.val+2),
            staircaseFactorFaceContribution n a.val l.val j.val := by
  rw [staircaseBoundarySum_survivors n hN]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro l hl
  apply Fintype.sum_equiv (survivorCutEquiv a.val l.val)
  intro r
  have hc (i : I) : (survivorWord a.val l.val r).count i = n i := by
    rw [survivorWord_count, l.property]
    by_cases hi : i=a.val
    · subst i
      simp only [Function.update_self, ite_true]
      exact Nat.sub_add_cancel a.property
    · simp [Function.update_of_ne hi, Ne.symm hi]
  rw [staircaseBoundaryContribution_survivor, staircase_countP_lt]
  simp only [hc, staircaseFactorFaceContribution]

/-- The same chain identity, indexed by the actual `n a+1` vertices of each factor. -/
theorem staircase_lattice_boundary_fixed (n : I → ℕ) (hN : 0 < ∑ i, n i) :
    staircaseBoundarySum n =
      ∑ a : {i : I // 0 < n i},
        ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
          ∑ j : Fin (n a.val+1),
            staircaseFactorFaceContribution n a.val l.val j.val := by
  rw [staircase_lattice_boundary n hN]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro l hl
  have he : l.val.count a.val+2 = n a.val+1 := by
    rw [l.property, Function.update_self]
    have hp := a.property
    omega
  exact Fintype.sum_equiv (finCongr he) _ _ (fun j => rfl)

/-- Any cochain evaluated on the lattice paths satisfies the signed product-boundary formula. -/
theorem staircase_lattice_boundary_evaluate {M : Type*} [AddCommGroup M]
    (n : I → ℕ) (hN : 0 < ∑ i, n i) (f : List (I → ℕ) → M) :
    (∑ l : StaircaseList n, ∑ t : Fin (l.val.length+1),
      (staircaseListSign l.val * (-1 : ℤ)^t.val) •
        f ((listStaircaseVertices l.val).eraseIdx t.val)) =
      ∑ a : {i : I // 0 < n i},
        ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
          ∑ j : Fin (n a.val+1),
            ((-1 : ℤ)^((∑ i ∈ Finset.univ.filter (fun i => i<a.val), n i)+j.val) *
              staircaseListSign l.val) •
              f ((listStaircaseVertices l.val).map (skipCoordinate a.val j.val)) := by
  have h := congrArg (Finsupp.linearCombination ℤ f) (staircase_lattice_boundary_fixed n hN)
  simpa only [staircaseBoundarySum, staircaseBoundaryContribution,
    staircaseFactorFaceContribution, map_sum, map_smul, Finsupp.linearCombination_single,
    smul_smul] using h

end AsymptoticSierksma
