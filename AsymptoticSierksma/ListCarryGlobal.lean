module
public import AsymptoticSierksma.ListCochainChains
public import AsymptoticSierksma.BarycentricChainSupport
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The homogeneous zero extension is closed on every list, in every length. -/
theorem listCarryCochain_cocycle_all {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (l : List V) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=2*k+2
  · exact listCarryCochain_cocycle p k label l hl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠2*k+1 := by have := hm.1; omega
    simp [listCarryCochain,tupleListCochain,hn]

/-- The actual least-lift correction is a coboundary identity on every list,
with no length or nondegeneracy assumption. -/
theorem listCarryPrimitive_coboundary_all {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (l : List V) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l)=
      listCarryCochain p (k+1) b l-listCarryCochain p (k+1) a l := by
  by_cases hl : l.length=2*k+3
  · exact listCarryPrimitive_coboundary p k a b l hl
  · have hz : evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠2*k+2 := by have := hm.1; omega
      simp [listCarryPrimitive,tupleListCochain,hn]
    have hn : l.length≠2*(k+1)+1 := by omega
    simpa [listCarryCochain,tupleListCochain,hn] using hz

/-- Carry closure is equality of genuine linear maps on the full integral
ordered-list chain module. -/
theorem listCarryCochain_comp_boundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) :
    (evalListCochain (listCarryCochain p k label)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,listCarryCochain_cocycle_all]

/-- Exact naturality in the full ordered-list cochain complex, including all
degenerate lists, with the explicit least-lift/AW primitive. -/
theorem listCarryPrimitive_comp_boundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) :
    (evalListCochain (listCarryPrimitive p k a b)).comp (orderedListBoundary V)=
      evalListCochain (listCarryCochain p (k+1) b)-evalListCochain (listCarryCochain p (k+1) a) := by
  ext l
  simp [Finsupp.lsingle_apply,listCarryPrimitive_coboundary_all]

/-- Cochain evaluation commutes with the actual chain map of a vertex map. -/
theorem evalListCochain_comp_chainMap {V W M : Type*} [AddCommGroup M]
    (φ : List W → M) (f : V → W) :
    (evalListCochain φ).comp (orderedListChainMap f)=evalListCochain (fun l => φ (l.map f)) := by
  ext l
  simp

end AsymptoticSierksma
