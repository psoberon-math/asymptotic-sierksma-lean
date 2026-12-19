module
public import AsymptoticSierksma.StaircaseList
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Appending the last step restores precisely its missing multiplicity. -/
def staircaseTerminalAppend (n : I → ℕ)
    (t : Σ a : {i // 0<n i}, StaircaseList (Function.update n a.val (n a.val-1))) :
    StaircaseList n := by
  refine ⟨t.2.val ++ [t.1.val], ?_⟩
  intro i
  rw [List.count_append,t.2.property]
  by_cases hi : i=t.1.val
  · subst i
    simp only [Function.update_self,List.count_singleton_self]
    exact Nat.sub_add_cancel t.1.property
  · simp [hi,Ne.symm hi]

/-- A nonempty staircase word has a final factor with positive multiplicity. -/
theorem staircaseList_ne_nil {n : I → ℕ} (hN : 0<∑i,n i) (l : StaircaseList n) : l.val ≠ [] := by
  intro h
  have hlen := staircaseList_length l
  rw [h,List.length_nil] at hlen
  omega

/-- Removing the last step gives the exact shorter factor word. -/
def staircaseTerminalRemove (n : I → ℕ) (hN : 0<∑i,n i) (l : StaircaseList n) :
    Σ a : {i // 0<n i}, StaircaseList (Function.update n a.val (n a.val-1)) := by
  let a := l.val.getLast (staircaseList_ne_nil hN l)
  have ha : 0<n a := by
    rw [← l.property]
    exact List.count_pos_iff.mpr (List.getLast_mem _)
  refine ⟨⟨a,ha⟩,⟨l.val.dropLast,?_⟩⟩
  intro i
  have hc := congrArg (List.count i) (List.dropLast_append_getLast (staircaseList_ne_nil hN l))
  change (l.val.dropLast ++ [a]).count i = l.val.count i at hc
  rw [List.count_append,l.property] at hc
  by_cases hi : i=a
  · subst i
    simp only [List.count_singleton_self] at hc
    simp only [Function.update_self]
    omega
  · simp [hi,Ne.symm hi] at hc ⊢
    exact hc

/-- Actual last-step decomposition, bijective for every positive total length. -/
def staircaseTerminalEquiv (n : I → ℕ) (hN : 0<∑i,n i) :
    StaircaseList n ≃ Σ a : {i // 0<n i}, StaircaseList (Function.update n a.val (n a.val-1)) where
  toFun := staircaseTerminalRemove n hN
  invFun := staircaseTerminalAppend n
  left_inv l := by
    apply Subtype.ext
    exact List.dropLast_append_getLast (staircaseList_ne_nil hN l)
  right_inv t := by
    rcases t with ⟨⟨a,ha⟩,l⟩
    have hlast : (l.val ++ [a]).getLast (staircaseList_ne_nil hN (staircaseTerminalAppend n ⟨⟨a,ha⟩,l⟩))=a :=
      List.getLast_append_singleton _
    have hdrop : (l.val ++ [a]).dropLast=l.val := List.dropLast_concat
    apply Sigma.ext
    · apply Subtype.ext
      exact hlast
    · apply (Subtype.heq_iff_coe_eq (by
        intro z
        dsimp only [staircaseTerminalRemove,staircaseTerminalAppend]
        rw [hlast])).mpr
      exact hdrop

@[simp]
theorem staircaseTerminalEquiv_symm_val (n : I → ℕ) (hN : 0<∑i,n i)
    (a : {i // 0<n i}) (l : StaircaseList (Function.update n a.val (n a.val-1))) :
    ((staircaseTerminalEquiv n hN).symm ⟨a,l⟩).val=l.val++[a.val] := rfl

/-- The forward decomposition reconstructs the original list exactly. -/
theorem staircaseTerminalEquiv_val (n : I → ℕ) (hN : 0<∑i,n i) (l : StaircaseList n) :
    ((staircaseTerminalEquiv n hN) l).2.val ++ [((staircaseTerminalEquiv n hN) l).1.val] = l.val :=
  List.dropLast_append_getLast (staircaseList_ne_nil hN l)

/-- Reindex every terminal boundary contribution by its last factor and
its uniquely shortened staircase word. -/
theorem sum_staircase_terminal {M : Type*} [AddCommMonoid M]
    (n : I → ℕ) (hN : 0<∑i,n i) (f : StaircaseList n → M) :
    (∑ l, f l) = ∑ a : {i // 0<n i},
      ∑ l : StaircaseList (Function.update n a.val (n a.val-1)),
        f (staircaseTerminalAppend n ⟨a,l⟩) := by
  rw [← Equiv.sum_comp (staircaseTerminalEquiv n hN).symm f]
  exact Fintype.sum_sigma _

end AsymptoticSierksma
