module
public import AsymptoticSierksma.RelativeOrderedCup
public import AsymptoticSierksma.BarycentricCellChains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The finite relative primitive evaluated on genuine ordered cells. -/
theorem relativeOrderedListCupPrimitive_coboundary [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (l : List V) (hl : l.length=(e+1)*n+e+2) (hnd : l.Nodup) (hcover : ∃ j,l.toFinset∈K j) :
    evalListCochain (relativeListCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j)))
      (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [List.nodup_ofFn] at hnd
  rw [relativeListCupPrimitive,tupleListCochain_boundary_ofFn,
    relativeOrderedTupleCupPrimitive_coboundary e n K u a hu ha c hnd hcover]
  exact (tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega) c).symm

/-- Arbitrary local list cochain data restrict to actual tuple cochains. -/
def tupleFromList (q : ℕ) (φ : List V → F) : TupleCochain F V q := fun c => φ (List.ofFn c)

/-- Restriction to tuples commutes with the actual signed differential. -/
theorem tupleFromList_coboundary (q : ℕ) (φ : List V → F) (c : Fin (q+2) → V) :
    tupleCoboundary F V q (tupleFromList q φ) c=
      evalListCochain φ (orderedListBoundaryWord (List.ofFn c)) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  rfl

/-- Finite local-character assembly with the exact geometric interface:
local primitives and invariance only on genuine ordered simplices. -/
theorem exists_invariant_ordered_relative_cup_primitive {G : Type*}
    [Group G] [MulAction G V] [DecidableEq V] [Fintype V]
    (e n : ℕ) (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1))
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀ j,TupleInvariant G (u j))
    (φ : Fin (n+1) → List V → F)
    (hφ : ∀ j l,l.length=e+2 → IsOrderedComplexWord (K j) l →
      evalListCochain (φ j) (orderedListBoundaryWord l)=tupleListCochain (e+2) (u j) l)
    (hφinv : ∀ j (g : G) l,l.length=e+1 → IsOrderedComplexWord (K j) l →
      φ j (l.map (fun v => g • v))=φ j l) :
    ∃ P : List V → F,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=(e+1)*n+e+2 → IsOrderedComplexWord L l →
        evalListCochain P (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  let a : Fin (n+1) → TupleCochain F V e := fun j => tupleFromList e (φ j)
  have ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c := by
    intro j c hci hcK
    change tupleCoboundary F V e (tupleFromList e (φ j)) c=u j c
    rw [tupleFromList_coboundary,hφ j _ (by simp)]
    · exact tupleListCochain_ofFn _ _ _
    · refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
      convert hcK using 1
      ext v
      letI : DecidableEq V := Classical.decEq V
      rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]
  have hai : ∀ j (g : G) c,tupleCarrier c∈K j →
      normalizeTuplePrimitive (a j) (fun i => g • c i)=normalizeTuplePrimitive (a j) c := by
    intro j
    apply normalizeTuplePrimitive_local_invariant (K j) (a j)
    intro g c hci hcK
    change φ j (List.ofFn (fun i => g • c i))=φ j (List.ofFn c)
    have h := hφinv j g (List.ofFn c) (by simp) (by
      refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
      convert hcK using 1
      ext v
      letI : DecidableEq V := Classical.decEq V
      rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier])
    simp only [List.map_ofFn] at h
    exact h
  refine ⟨relativeListCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j)),?_,?_⟩
  · exact relativeListCupPrimitive_invariant e n K hK u _ huinv hai
  · intro l hl hlK
    apply relativeOrderedListCupPrimitive_coboundary e n K u a hu ha l hl hlK.1
    rcases hlK.2 with he | hface
    · have hh := hl
      rw [he,List.length_nil] at hh
      omega
    · exact hcover _ (by convert hface using 1 <;> ext v <;> simp)

end AsymptoticSierksma
