module
public import AsymptoticSierksma.AffineDiskMixedChartPrimitive
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Exact naturality of the actual ordered moving-character product. -/
theorem affineMovingTupleProduct_map {V W : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→W→ZMod p) (f : V→W) (c : Fin (2*n+3)→V) :
    affineMovingTupleProduct p n label (f∘c)=
      affineMovingTupleProduct p n (fun i=>label i∘f) c := by
  unfold affineMovingTupleProduct affineTupleDegreeTransport
  rw [uniformTupleCup_eq_prod,uniformTupleCup_eq_prod]
  rfl

/-- The concrete mixed moving-carry and fixed-coordinate reference. -/
def affineMixedListReference {V : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→V→ZMod p) (b : Fin (q+1)→V→ZMod p) : List V→ZMod p :=
  tupleListCochain ((2*n+2)+(q+1)+1)
    (tupleCup (affineMovingTupleProduct p n label) (affineCoordinateCup (q+1) b))

/-- Pulling back the actual list reference is exactly composition of all labels. -/
theorem affineMixedListReference_map {V W : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→W→ZMod p) (b : Fin (q+1)→W→ZMod p)
    (f : V→W) (l : List V) :
    affineMixedListReference p n q label b (l.map f)=
      affineMixedListReference p n q (fun i=>label i∘f) (fun i=>b i∘f) l := by
  apply tupleListCochain_map
  intro c
  unfold tupleCup
  change affineMovingTupleProduct p n label (f∘tupleSegment c 0 (2*n+2) (by omega)) * _ = _
  rw [affineMovingTupleProduct_map]
  rfl

/-- The exact mixed reference is invariant on every list, including degenerate
lists, under character-equivariant moving labels and invariant fixed labels. -/
theorem affineMixedListReference_invariant {G V : Type*} [Group G] [MulAction G V]
    (p n q : ℕ) [Fact p.Prime] (χ : Fin (n+1)→G→ZMod p)
    (label : Fin (n+1)→V→ZMod p) (b : Fin (q+1)→V→ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g)
    (hb : ∀(g:G) i v,b i (g • v)=b i v) (g : G) (l : List V) :
    affineMixedListReference p n q label b (l.map (fun v=>g • v))=
      affineMixedListReference p n q label b l := by
  apply tupleListCochain_map
  intro c
  unfold tupleCup
  change affineMovingTupleProduct p n label (fun i=>g • tupleSegment c 0 (2*n+2) (by omega) i) * _ = _
  rw [affineMovingTupleProduct_invariant p n χ label hlabel g]
  congr 1
  exact affineCoordinateCup_invariant (q+1) b hb g _

/-- The mixed reference is closed on the entire actual signed list complex. -/
theorem affineMixedListReference_comp_boundary {V : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→V→ZMod p) (b : Fin (q+1)→V→ZMod p) :
    (evalListCochain (affineMixedListReference p n q label b)).comp (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _
    (tupleCup_closed _ _ (affineMovingTupleProduct_closed p n label)
      (affineCoordinateCup_closed (q+1) b))

end AsymptoticSierksma
