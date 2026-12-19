module

public import AsymptoticSierksma.StaircaseCuts

/-! The surviving staircase faces are precisely the staircase subdivisions
of the factor faces. This file proves the lattice-vertex identity. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- Insert the missing vertex `j` into factor `a`, leaving all other coordinates alone. -/
def skipCoordinate (a : I) (j : ℕ) (v : I → ℕ) : I → ℕ :=
  fun i => if i = a then if v i < j then v i else v i+1 else v i

theorem skipCoordinate_zero (a : I) (j : ℕ) (hj : 0 < j) :
    skipCoordinate a j 0 = 0 := by
  funext i
  simp [skipCoordinate, hj]

theorem skipCoordinate_add_single (a b : I) (j : ℕ) (v : I → ℕ) :
    skipCoordinate a (j + if b=a then 1 else 0) (v + Pi.single b 1) =
      skipCoordinate a j v + Pi.single b 1 := by
  funext i
  by_cases hi : i=a
  · subst i
    by_cases hb : b=a
    · subst b
      simp only [skipCoordinate, ite_true, Pi.add_apply, Pi.single_eq_same]
      split_ifs <;> omega
    · simp [skipCoordinate, hb, Ne.symm hb]
  · simp [skipCoordinate, hi, Pi.add_apply]

/-- Deleting the extra path vertex equals inserting the omitted factor vertex
into every vertex of the shorter path. -/
theorem listStaircaseVertices_survivor (a : I) (pre post : List I)
    (hp : OccurrencePrefix a pre) :
    (listStaircaseVertices (pre ++ a :: post)).eraseIdx pre.length =
      (listStaircaseVertices (pre ++ post)).map (skipCoordinate a (pre.count a)) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.count_nil,
      listStaircaseVertices, List.eraseIdx_zero, List.tail_cons]
    congr 1
    funext v i
    by_cases hi : i=a <;> simp [skipCoordinate, hi]
  | cons b pre ih =>
    have hp' : OccurrencePrefix a pre := by
      rcases (occurrencePrefix_cons_iff a b pre).mp hp with ⟨rfl,h⟩ | ⟨_,hp'⟩
      · exact Or.inl rfl
      · exact hp'
    have hc : 0 < (b :: pre).count a := occurrencePrefix_count_pos hp (by simp)
    simp only [List.cons_append, List.length_cons, listStaircaseVertices,
      List.eraseIdx_cons_succ, List.eraseIdx_map, ih hp', List.map_cons, List.map_map]
    rw [skipCoordinate_zero a _ hc]
    congr 2
    funext v
    simpa only [List.count_cons, beq_iff_eq, Function.comp_apply] using
      (skipCoordinate_add_single a b (pre.count a) v).symm

/-- The terminal surviving face is the original shorter path. -/
theorem listStaircaseVertices_terminal (a : I) (l : List I) :
    (listStaircaseVertices (l ++ [a])).eraseIdx (l.length+1) = listStaircaseVertices l := by
  induction l with
  | nil => simp [listStaircaseVertices]
  | cons b l ih =>
    simp only [List.cons_append, List.length_cons, listStaircaseVertices,
      List.eraseIdx_cons_succ, List.eraseIdx_map, ih]

theorem listStaircaseVertices_le_count (l : List I) (v : I → ℕ)
    (hv : v ∈ listStaircaseVertices l) (i : I) : v i ≤ l.count i := by
  induction l generalizing v with
  | nil =>
    have h : v = 0 := by simpa [listStaircaseVertices] using hv
    subst v
    rfl
  | cons b l ih =>
    simp only [listStaircaseVertices, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨u,hu,rfl⟩
    · exact Nat.zero_le _
    · change u i + (Pi.single b (1 : ℕ) : I → ℕ) i ≤ _
      rw [List.count_cons]
      by_cases hb : b=i
      · subst b
        simpa only [Pi.single_eq_same, beq_self_eq_true, ite_true] using
          Nat.add_le_add_right (ih u hu) 1
      · rw [Pi.single_eq_of_ne (Ne.symm hb)]
        simpa only [beq_iff_eq, hb, ite_false, add_zero] using ih u hu

theorem skipCoordinate_map_terminal (a : I) (l : List I) :
    (listStaircaseVertices l).map (skipCoordinate a (l.count a+1)) =
      listStaircaseVertices l := by
  calc
    _ = (listStaircaseVertices l).map id := by
      apply List.map_congr_left
      intro v hv
      funext i
      by_cases hi : i=a
      · subst i
        simp [skipCoordinate, Nat.lt_succ_of_le (listStaircaseVertices_le_count l v hv a)]
      · simp [skipCoordinate, hi]
    _ = _ := List.map_id _

/-- The actual full word associated to one surviving face over a shorter word. -/
def survivorWord (a : I) (l : List I) : SurvivorCut a l → List I
  | none => l ++ [a]
  | some r => r.val.1 ++ a :: r.val.2

/-- Its deleted path vertex. -/
def survivorVertex (a : I) (l : List I) : SurvivorCut a l → ℕ
  | none => l.length+1
  | some r => r.val.1.length

/-- The survivor bijection preserves the full face geometry for every
root/interior cut, with the terminal case stated separately above. -/
theorem survivorWord_face_some (a : I) (l : List I) (r : OccurrenceCut a l) :
    (listStaircaseVertices (survivorWord a l (some r))).eraseIdx
      (survivorVertex a l (some r)) =
      (listStaircaseVertices l).map (skipCoordinate a (survivorCutEquiv a l (some r)).val) := by
  simpa only [survivorWord, survivorVertex, survivorCutEquiv_some,
    Fin.val_castSucc, occurrenceCutEquiv_val, r.property.1] using
      listStaircaseVertices_survivor a r.val.1 r.val.2 r.property.2

/-- Every surviving face, including both endpoints, is the shorter staircase
in the corresponding factor face. -/
theorem survivorWord_face (a : I) (l : List I) (r : SurvivorCut a l) :
    (listStaircaseVertices (survivorWord a l r)).eraseIdx (survivorVertex a l r) =
      (listStaircaseVertices l).map (skipCoordinate a (survivorCutEquiv a l r).val) := by
  cases r with
  | none =>
    simpa only [survivorWord, survivorVertex, survivorCutEquiv_none, Fin.val_last,
      skipCoordinate_map_terminal] using listStaircaseVertices_terminal a l
  | some r => exact survivorWord_face_some a l r

theorem survivorWord_count (a : I) (l : List I) (r : SurvivorCut a l) (i : I) :
    (survivorWord a l r).count i = l.count i + if a=i then 1 else 0 := by
  cases r with
  | none => simp [survivorWord, List.count_cons]
  | some r =>
    have hc := congrArg (List.count i) r.property.1
    simp only [List.count_append] at hc
    simp only [survivorWord, List.count_append, List.count_cons, beq_iff_eq]
    omega

/-- The bijection also preserves the exact signed product-boundary coefficient. -/
theorem survivorWord_sign (a : I) (l : List I) (r : SurvivorCut a l) :
    staircaseListSign (survivorWord a l r) * (-1 : ℤ)^(survivorVertex a l r) =
      (-1)^((survivorWord a l r).countP (fun b => decide (b<a)) +
        (survivorCutEquiv a l r).val) * staircaseListSign l := by
  cases r with
  | none =>
    have h := staircaseListSign_boundary l [] a
    simp only [List.append_nil] at h
    simp only [survivorWord, survivorVertex, survivorCutEquiv_none, Fin.val_last,
      pow_succ, pow_add] at *
    linear_combination -h
  | some r =>
    simpa only [survivorWord, survivorVertex, survivorCutEquiv_some, Fin.val_castSucc,
      occurrenceCutEquiv_val, r.property.1] using
        staircaseListSign_boundary r.val.1 r.val.2 a

end AsymptoticSierksma
