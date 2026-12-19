module

public import AsymptoticSierksma.StaircaseSigns
public import Mathlib.Data.List.InsertIdx
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The local interior-face cancellation of two staircase simplices whose
step words differ by swapping adjacent distinct factor labels. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- The full sequence of lattice vertices visited by a step word. -/
def listStaircaseVertices : List I → List (I → ℕ)
  | [] => [0]
  | a :: l => 0 :: (listStaircaseVertices l).map (fun v => v + Pi.single a 1)

@[simp]
theorem length_listStaircaseVertices (l : List I) :
    (listStaircaseVertices l).length = l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listStaircaseVertices, ih]

/-- The list formulation records exactly the number of preceding steps in each factor. -/
theorem getElem_listStaircaseVertices (l : List I) (t : ℕ) (ht : t ≤ l.length) (i : I) :
    ((listStaircaseVertices l)[t]'(by simpa using Nat.lt_succ_of_le ht)) i =
      (l.take t).count i := by
  induction l generalizing t with
  | nil =>
    have : t = 0 := by simpa using ht
    subst t
    rfl
  | cons a l ih =>
    cases t with
    | zero => rfl
    | succ t =>
      have ht' : t ≤ l.length := by simpa using ht
      change ((((listStaircaseVertices l).map (fun v : I → ℕ => v + Pi.single a 1))[t]'(by
        simpa using Nat.lt_succ_of_le ht')) : I → ℕ) i = _
      rw [List.getElem_map]
      simp only [Pi.add_apply, List.take_succ_cons, List.count_cons]
      rw [ih t ht']
      congr 1
      by_cases ha : a = i
      · subst a
        simp only [Pi.single_eq_same, beq_self_eq_true, ite_true]
      · rw [Pi.single_eq_of_ne (Ne.symm ha)]
        simp only [beq_iff_eq, ha, ite_false]

/-- The two adjacent shuffles have exactly the same interior face. -/
theorem listStaircaseVertices_swap_eraseIdx (pre post : List I) (a b : I) :
    (listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1) =
      (listStaircaseVertices (pre ++ b :: a :: post)).eraseIdx (pre.length+1) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, listStaircaseVertices,
      List.map_cons, List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      List.map_map]
    congr 2
    funext v
    simp [add_comm, add_left_comm]
  | cons c pre ih =>
    simp only [List.cons_append, List.length_cons, listStaircaseVertices,
      List.eraseIdx_cons_succ, List.eraseIdx_map, ih]

/-- The signed contributions of that common interior face cancel integrally. -/
theorem staircase_interior_face_cancellation (pre post : List I) (a b : I)
    (hab : a ≠ b) :
    staircaseListSign (pre ++ a :: b :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1)) +
    staircaseListSign (pre ++ b :: a :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ b :: a :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1)) = 0 := by
  rw [listStaircaseVertices_swap_eraseIdx pre post a b,
    staircaseListSign_swap pre post a b hab, neg_smul, neg_add_cancel]

variable [Fintype I]

/-- An actual interior-face term, restricted to the prescribed word multiplicities. -/
def staircaseInteriorTerm (n : I → ℕ) (pre post : List I) (a b : I) :
    List (I → ℕ) →₀ ℤ :=
  if a ≠ b ∧ ∀ i, (pre ++ a :: b :: post).count i = n i then
    staircaseListSign (pre ++ a :: b :: post) •
      Finsupp.single
        ((listStaircaseVertices (pre ++ a :: b :: post)).eraseIdx (pre.length+1))
        ((-1 : ℤ)^(pre.length+1))
  else 0

theorem staircaseInteriorTerm_add_swap (n : I → ℕ) (pre post : List I) (a b : I) :
    staircaseInteriorTerm n pre post a b + staircaseInteriorTerm n pre post b a = 0 := by
  have hc : (∀ i, (pre ++ a :: b :: post).count i = n i) ↔
      (∀ i, (pre ++ b :: a :: post).count i = n i) := by
    simp only [List.count_append, List.count_cons, add_comm, add_left_comm]
  by_cases h : a ≠ b ∧ ∀ i, (pre ++ a :: b :: post).count i = n i
  · have h' : b ≠ a ∧ ∀ i, (pre ++ b :: a :: post).count i = n i :=
      ⟨Ne.symm h.1, hc.mp h.2⟩
    simpa only [staircaseInteriorTerm, ite_eq_left h, ite_eq_left h'] using
      staircase_interior_face_cancellation pre post a b h.1
  · have h' : ¬(b ≠ a ∧ ∀ i, (pre ++ b :: a :: post).count i = n i) :=
      fun hb => h ⟨Ne.symm hb.1, hc.mpr hb.2⟩
    simp only [staircaseInteriorTerm, ite_eq_right h, ite_eq_right h', add_zero]

/-- All interior contributions cancel, by a fixed-point-free swap involution. -/
theorem sum_staircaseInteriorTerm (n : I → ℕ) (pre post : List I) :
    (∑ a : I, ∑ b : I, staircaseInteriorTerm n pre post a b) = 0 := by
  rw [← Fintype.sum_prod_type (fun ab : I × I => staircaseInteriorTerm n pre post ab.1 ab.2)]
  apply Finset.sum_involution (fun ab _ => (ab.2, ab.1))
  · intro ab hab
    exact staircaseInteriorTerm_add_swap n pre post ab.1 ab.2
  · intro ab hab hne he
    have heq : ab.1 = ab.2 := congrArg Prod.snd he
    exact hne (by simp [staircaseInteriorTerm, heq])
  · simp
  · simp

end AsymptoticSierksma
