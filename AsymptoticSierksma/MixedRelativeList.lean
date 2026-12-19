module
public import AsymptoticSierksma.MixedRelativeCup
public import AsymptoticSierksma.AffineDiskRelativeList
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The genuine mixed-degree relative primitive on integral ordered chains. -/
def mixedRelativeListPrimitive {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) : List V→F :=
  tupleListCochain (r+s+2) (mixedRelativeTuplePrimitive K L u v a b)

/-- The actual signed boundary equation on every covered genuine simplex. -/
theorem mixedRelativeListPrimitive_boundary [DecidableEq V] {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0)
    (ha : ∀c,Function.Injective c →tupleCarrier c∈K →tupleCoboundary F V r a c=u c)
    (hb : ∀c,Function.Injective c →tupleCarrier c∈L →tupleCoboundary F V s b c=v c)
    (l : List V) (hl : l.length=r+s+3) (hnd : l.Nodup)
    (hcover : l.toFinset∈K ∨ l.toFinset∈L) :
    evalListCochain (mixedRelativeListPrimitive K L u v a b) (orderedListBoundaryWord l)=
      tupleListCochain ((r+1)+(s+1)+1) (tupleCup u v) l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [List.nodup_ofFn] at hnd
  rw [mixedRelativeListPrimitive,tupleListCochain_boundary_ofFn,
    mixedRelativeTuplePrimitive_boundary K L u v a b hu hv ha hb c hnd hcover,
    tupleListCochain_ofFn_full_segment (r+s+2) ((r+1)+(s+1)) (tupleCup u v) (by omega)]
  unfold tupleCup
  congr 1 <;> apply congrArg <;> funext i <;> apply congrArg c <;> apply Fin.ext <;>
    simp [tupleSegment]

/-- Relative zero holds on all lists carried by an individual side,
including degenerate lists and lengths other than the cochain degree. -/
theorem mixedRelativeListPrimitive_zero_on {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) (B : Set V)
    (hv : ∀c,(∀i,c i∈B) →v c=0) (hb : ∀c,(∀i,c i∈B) →b c=0)
    (l : List V) (hl : ∀w∈l,w∈B) :
    mixedRelativeListPrimitive K L u v a b l=0 :=
  tupleListCochain_zero_on_set _ B
    (mixedRelativeTuplePrimitive_zero_on K L u v a b B hv hb) l hl

/-- Exact invariance of the mixed relative primitive on all ordered lists. -/
theorem mixedRelativeListPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G) t,t∈K→g • t∈K) (hL : ∀(g:G) t,t∈L→g • t∈L)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : TupleInvariant G u) (hv : TupleInvariant G v)
    (ha : ∀(g:G) c,Function.Injective c →tupleCarrier c∈K →a (fun i=>g • c i)=a c)
    (hb : ∀(g:G) c,Function.Injective c →tupleCarrier c∈L →b (fun i=>g • c i)=b c)
    (g:G) (l:List V) :
    mixedRelativeListPrimitive K L u v a b (l.map (fun w=>g • w))=
      mixedRelativeListPrimitive K L u v a b l :=
  tupleListCochain_map _ _ _ _
    (mixedRelativeTuplePrimitive_invariant K L hK hL u v a b hu hv ha hb g) l

/-- The mixed reference is closed against the actual integral boundary. -/
theorem mixedListReference_comp_boundary {r s : ℕ}
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0) :
    (evalListCochain (tupleListCochain ((r+1)+(s+1)+1) (tupleCup u v))).comp
      (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _ (tupleCup_closed u v hu hv)

end AsymptoticSierksma
