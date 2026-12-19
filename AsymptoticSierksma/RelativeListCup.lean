module
public import AsymptoticSierksma.TupleListCochains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The genuine ordered finite cup product on arbitrary lists, extended by
zero outside its cohomological degree. -/
def uniformListCup (e n : ℕ) (u : Fin n → TupleCochain F V (e+1)) : List V → F :=
  tupleListCochain ((e+1)*n+1) (uniformTupleCup e n u)

/-- The explicit finite relative primitive, on actual lists. -/
def relativeListCupPrimitive (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) : List V → F :=
  tupleListCochain ((e+1)*n+e+1) (relativeTupleCupPrimitive e n K u a)

/-- Any finite ordered family of actual closed factors is closed in the
full signed integral list complex. -/
theorem uniformListCup_comp_boundary (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0) :
    (evalListCochain (uniformListCup e n u)).comp (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _ (uniformTupleCup_closed e n u hu)

/-- The actual integral boundary of a covered simplex evaluates to the
original ordered product under the finite relative primitive. -/
theorem relativeListCupPrimitive_coboundary [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (l : List V) (hl : l.length=(e+1)*n+e+2) (hcover : ∃ j,l.toFinset∈K j) :
    evalListCochain (relativeListCupPrimitive e n K u a) (orderedListBoundaryWord l)=
      uniformListCup e (n+1) u l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [relativeListCupPrimitive,tupleListCochain_boundary_ofFn,
    relativeTupleCupPrimitive_coboundary e n K u a hu ha c hcover]
  exact (tupleListCochain_ofFn_full_segment _ _ _ (by simp only [Nat.mul_succ]; omega) c).symm

/-- The relative primitive descends to invariant orbit list cochains. Local
invariance is required only on the corresponding local subcomplex. -/
theorem relativeListCupPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c)
    (g : G) (l : List V) :
    relativeListCupPrimitive e n K u a (l.map (fun v => g • v))=
      relativeListCupPrimitive e n K u a l :=
  tupleListCochain_map _ _ _ _ (relativeTupleCupPrimitive_invariant e n K hK u a hu ha g) l

/-- A finite whole-simplex cover with actual local-character primitives
produces an actual invariant primitive for the full ordered cup product.
There is no Euler, bundle, or product-coboundary assumption. -/
theorem exists_invariant_relative_cup_primitive {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (e n : ℕ) (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (hainv : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c) :
    ∃ P : List V → F,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=(e+1)*n+e+2 → l.toFinset∈L →
        evalListCochain P (orderedListBoundaryWord l)=uniformListCup e (n+1) u l := by
  refine ⟨relativeListCupPrimitive e n K u a,?_,?_⟩
  · exact relativeListCupPrimitive_invariant e n K hK u a huinv hainv
  · intro l hl hL
    exact relativeListCupPrimitive_coboundary e n K u a hu ha l hl (hcover l.toFinset hL)

end AsymptoticSierksma
