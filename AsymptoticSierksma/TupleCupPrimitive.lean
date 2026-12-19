module
public import AsymptoticSierksma.TupleCochains
public import AsymptoticSierksma.GradedCochains
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Consecutive two-factor transgression on arbitrary vertex tuples. -/
def tupleCupPrimitive {F V : Type*} [Field F] {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) :
    TupleCochain F V (r+s+1) := fun c =>
  a (tupleSegment c 0 r (by omega))*v (tupleSegment c r (s+1) (by omega)) +
  (-1:F)^(r+1)*u' (tupleSegment c 0 (r+1) (by omega))*b (tupleSegment c (r+1) s (by omega))

/-- Evaluating a tuple cochain at ordinal slots creates an invariant cochain;
the auxiliary colors are ignored, so no structure on the vertices is needed. -/
def tupleLiftAt {F V : Type*} [Field F] {N q : ℕ}
    (c : Fin (N+1) → V) (u : TupleCochain F V q) : OrderedJoinCochain F ℤ N q :=
  ⟨fun σ => u (fun i => c (σ.positions i)), by intro σ t; rfl⟩

@[simp] theorem tupleLiftAt_coboundary {F V : Type*} [Field F] {N q : ℕ}
    (c : Fin (N+1) → V) (u : TupleCochain F V q) :
    joinCoboundary F ℤ N q (tupleLiftAt c u)=tupleLiftAt c (tupleCoboundary F V q u) := rfl

/-- The explicit transgression has exactly the two-factor cup difference
as its actual alternating boundary. -/
theorem tupleCupPrimitive_coboundary {F V : Type*} [Field F] {r s : ℕ}
    (a : TupleCochain F V r) (u u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v v' : TupleCochain F V (s+1))
    (ha : tupleCoboundary F V r a=u-u') (hb : tupleCoboundary F V s b=v-v')
    (hu' : tupleCoboundary F V (r+1) u'=0) (hv : tupleCoboundary F V (s+1) v=0)
    (c : Fin (r+s+3) → V) :
    tupleCoboundary F V (r+s+1) (tupleCupPrimitive a u' b v) c=
      u (tupleSegment c 0 (r+1) (by omega))*v (tupleSegment c (r+1) (s+1) (by omega)) -
      u' (tupleSegment c 0 (r+1) (by omega))*v' (tupleSegment c (r+1) (s+1) (by omega)) := by
  have h := orderedCupPrimitive_coboundary F ℤ
    (tupleLiftAt c a) (tupleLiftAt c u) (tupleLiftAt c u')
    (tupleLiftAt c b) (tupleLiftAt c v) (tupleLiftAt c v')
    (by rw [tupleLiftAt_coboundary,ha]; rfl)
    (by rw [tupleLiftAt_coboundary,hb]; rfl)
    (by rw [tupleLiftAt_coboundary,hu']; rfl)
    (by rw [tupleLiftAt_coboundary,hv]; rfl)
    (OrderedJoinFace.top (fun _ => (0:ℤ)))
  convert h using 1
  · unfold tupleCoboundary joinCoboundary joinCoboundaryRaw
    dsimp
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simp only [orderedCupPrimitive,Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree]
    dsimp [tupleCupPrimitive,tupleLiftAt,OrderedJoinFace.castDegree,
      OrderedJoinFace.segment,OrderedJoinFace.delete,OrderedJoinFace.top]
    unfold tupleSegment
    ring
  · rfl

end AsymptoticSierksma
