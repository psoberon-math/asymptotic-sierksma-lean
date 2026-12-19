module
public import AsymptoticSierksma.RelativeCupInvariant
public import AsymptoticSierksma.ListCarryGlobal
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The tuple alternating differential is literally evaluation against the
actual signed integral list boundary. -/
theorem tupleListCochain_boundary_ofFn (q : ℕ) (u : TupleCochain F V q)
    (c : Fin (q+2) → V) :
    evalListCochain (tupleListCochain (q+1) u) (orderedListBoundaryWord (List.ofFn c))=
      tupleCoboundary F V q u c := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [tupleListCochain_ofFn]
  rfl

/-- Any homogeneous tuple cocycle is closed on the full ordered-list complex,
including arbitrary degenerate lists and all lengths. -/
theorem tupleListCochain_cocycle_all (q : ℕ) (u : TupleCochain F V q)
    (hu : tupleCoboundary F V q u=0) (l : List V) :
    evalListCochain (tupleListCochain (q+1) u) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=q+2
  · obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
    rw [tupleListCochain_boundary_ofFn,hu]
    rfl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠q+1 := by have := hm.1; omega
    simp [tupleListCochain,hn]

/-- The generic tuple closure theorem as an identity of actual chain maps. -/
theorem tupleListCochain_comp_boundary (q : ℕ) (u : TupleCochain F V q)
    (hu : tupleCoboundary F V q u=0) :
    (evalListCochain (tupleListCochain (q+1) u)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,tupleListCochain_cocycle_all q u hu]

/-- Arbitrary whole-tuple equivariance gives actual list-cochain invariance. -/
theorem tupleListCochain_map {W : Type*} (q : ℕ) (u : TupleCochain F V q)
    (v : TupleCochain F W q) (f : V → W)
    (h : ∀ c,v (fun i => f (c i))=u c) (l : List V) :
    tupleListCochain (q+1) v (l.map f)=tupleListCochain (q+1) u l := by
  by_cases hl : l.length=q+1
  · obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,tupleListCochain_ofFn,Function.comp_apply]
    exact h c
  · simp [tupleListCochain,hl]

/-- The carrier in the tuple and actual list descriptions is the same. -/
theorem toFinset_ofFn_eq_tupleCarrier [DecidableEq V] {q : ℕ} (c : Fin (q+1) → V) :
    (List.ofFn c).toFinset=tupleCarrier c := by
  ext v
  rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]

/-- Evaluating a degree-filtered cochain on a tuple with the same length
expressed differently is its full consecutive restriction. -/
theorem tupleListCochain_ofFn_full_segment (q r : ℕ) (u : TupleCochain F V r)
    (h : q=r) (c : Fin (q+1) → V) :
    tupleListCochain (r+1) u (List.ofFn c)=u (tupleSegment c 0 r (by omega)) := by
  subst r
  rw [tupleListCochain_ofFn]
  congr 1
  funext i
  simp [tupleSegment]

end AsymptoticSierksma
