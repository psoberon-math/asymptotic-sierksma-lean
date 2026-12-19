module
public import AsymptoticSierksma.RelativeListCup
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The explicit finite AW transgression as an actual homogeneous list cochain. -/
def uniformListCupPrimitive (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) : List V → F :=
  tupleListCochain ((e+1)*n+e+1) (uniformTupleCupPrimitive e n u v a)

/-- Finite family naturality on every relevant actual ordered list, with no
nondegeneracy requirement. -/
theorem uniformListCupPrimitive_coboundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0)
    (l : List V) (hl : l.length=(e+1)*n+e+2) :
    evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l-uniformListCup e (n+1) v l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [uniformListCupPrimitive,tupleListCochain_boundary_ofFn,
    uniformTupleCupPrimitive_coboundary e n u v a ha hu hv c]
  unfold uniformListCup
  rw [tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega),
    tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega)]

/-- Finite-family naturality is a cochain identity in every list degree. -/
theorem uniformListCupPrimitive_coboundary_all (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0) (l : List V) :
    evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l-uniformListCup e (n+1) v l := by
  by_cases hl : l.length=(e+1)*n+e+2
  · exact uniformListCupPrimitive_coboundary e n u v a ha hu hv l hl
  · have hz : evalListCochain (uniformListCupPrimitive e n u v a) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠(e+1)*n+e+1 := by have := hm.1; omega
      simp [uniformListCupPrimitive,tupleListCochain,hn]
    have hn : l.length≠(e+1)*(n+1)+1 := by simp only [Nat.mul_succ]; omega
    simpa [uniformListCup,tupleListCochain,hn] using hz

/-- Exact naturality of an arbitrary positive-degree family, as an equality
of linear maps on the entire integral ordered-list chain module. -/
theorem uniformListCupPrimitive_comp_boundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ j,tupleCoboundary F V e (a j)=u j-v j)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (hv : ∀ j,tupleCoboundary F V (e+1) (v j)=0) :
    (evalListCochain (uniformListCupPrimitive e n u v a)).comp (orderedListBoundary V)=
      evalListCochain (uniformListCup e (n+1) u)-evalListCochain (uniformListCup e (n+1) v) := by
  ext l
  simp [Finsupp.lsingle_apply,uniformListCupPrimitive_coboundary_all e n u v a ha hu hv]

/-- The finite-family transgression is invariant under the actual common
group action whenever the individual factors and corrections are. -/
theorem uniformListCupPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (e n : ℕ) (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j)) (hv : ∀ j,TupleInvariant G (v j))
    (ha : ∀ j,TupleInvariant G (a j)) (g : G) (l : List V) :
    uniformListCupPrimitive e n u v a (l.map (fun v => g • v))=uniformListCupPrimitive e n u v a l :=
  tupleListCochain_map _ _ _ _ (uniformTupleCupPrimitive_invariant e n u v a hu hv ha g) l

end AsymptoticSierksma
