module
public import AsymptoticSierksma.RelativeOrderedCup
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- Extend the genuine local primitive, retaining only injective simplices. -/
def orderedLocalPrimitive {r : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V r) := extendTupleCochain K (normalizeTuplePrimitive a)

theorem orderedLocalPrimitive_boundary {r : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V r) (c : Fin (r+2)→V)
    (hc : Function.Injective c) (hK : tupleCarrier c∈K) :
    tupleCoboundary F V r (orderedLocalPrimitive K a) c=tupleCoboundary F V r a c := by
  rw [orderedLocalPrimitive,extendTupleCochain_coboundary K _ c hK,
    normalizeTuplePrimitive_coboundary a c hc]

/-- The two relative factors may have different degrees: moving carry
products and fixed coordinate products fit without artificial equalization. -/
def mixedRelativeTuplePrimitive {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) : TupleCochain F V (r+s+1) :=
  tupleCupPrimitive (orderedLocalPrimitive K a)
    (relativeTupleCocycle K u (normalizeTuplePrimitive a)) (orderedLocalPrimitive L b) v

/-- Actual alternating boundary on every genuine simplex covered by either
local subcomplex. Local equations are needed only on genuine simplices. -/
theorem mixedRelativeTuplePrimitive_boundary {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0)
    (ha : ∀ c,Function.Injective c →tupleCarrier c∈K →tupleCoboundary F V r a c=u c)
    (hb : ∀ c,Function.Injective c →tupleCarrier c∈L →tupleCoboundary F V s b c=v c)
    (c : Fin (r+s+3)→V) (hc : Function.Injective c)
    (hcover : tupleCarrier c∈K ∨ tupleCarrier c∈L) :
    tupleCoboundary F V (r+s+1) (mixedRelativeTuplePrimitive K L u v a b) c=
      u (tupleSegment c 0 (r+1) (by omega))*v (tupleSegment c (r+1) (s+1) (by omega)) := by
  rw [mixedRelativeTuplePrimitive,tupleCupPrimitive_coboundary
    (orderedLocalPrimitive K a) u (relativeTupleCocycle K u (normalizeTuplePrimitive a))
    (orderedLocalPrimitive L b) v (relativeTupleCocycle L v (normalizeTuplePrimitive b))
    (by simp [relativeTupleCocycle,orderedLocalPrimitive])
    (by simp [relativeTupleCocycle,orderedLocalPrimitive])
    (relativeTupleCocycle_closed K u _ hu) hv]
  suffices hz : relativeTupleCocycle K u (normalizeTuplePrimitive a)
      (tupleSegment c 0 (r+1) (by omega))*
      relativeTupleCocycle L v (normalizeTuplePrimitive b)
        (tupleSegment c (r+1) (s+1) (by omega))=0 by rw [hz,sub_zero]
  rcases hcover with hK | hL
  · apply mul_eq_zero.mpr;left
    change u _-tupleCoboundary F V r (orderedLocalPrimitive K a) _=0
    rw [orderedLocalPrimitive_boundary K a _ (tupleSegment_injective c hc _ _ _)
      (tupleCarrier_restriction_mem K c hK _),
      ha _ (tupleSegment_injective c hc _ _ _) (tupleCarrier_restriction_mem K c hK _),sub_self]
  · apply mul_eq_zero.mpr;right
    change v _-tupleCoboundary F V s (orderedLocalPrimitive L b) _=0
    rw [orderedLocalPrimitive_boundary L b _ (tupleSegment_injective c hc _ _ _)
      (tupleCarrier_restriction_mem L c hL _),
      hb _ (tupleSegment_injective c hc _ _ _) (tupleCarrier_restriction_mem L c hL _),sub_self]

/-- The mixed primitive keeps the required relative boundary normalization:
if the fixed product and its local primitive vanish there, so does the
whole moving/fixed transgression. -/
theorem mixedRelativeTuplePrimitive_zero_on {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) (B : Set V)
    (hv : ∀c,(∀i,c i∈B) →v c=0) (hb : ∀c,(∀i,c i∈B) →b c=0)
    (c : Fin (r+s+2)→V) (hc : ∀i,c i∈B) :
    mixedRelativeTuplePrimitive K L u v a b c=0 := by
  classical
  have hv' := hv (tupleSegment c r (s+1) (by omega)) (fun i=>hc _)
  have hb' := hb (tupleSegment c (r+1) s (by omega)) (fun i=>hc _)
  simp [mixedRelativeTuplePrimitive,tupleCupPrimitive,hv',orderedLocalPrimitive,
    extendTupleCochain,normalizeTuplePrimitive,hb']

/-- Equivariance survives extension by zero and the mixed-degree formula;
local primitives are only required invariant on their genuine local cells. -/
theorem mixedRelativeTuplePrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G) t,t∈K→g • t∈K) (hL : ∀(g:G) t,t∈L→g • t∈L)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : TupleInvariant G u) (hv : TupleInvariant G v)
    (ha : ∀(g:G) c,Function.Injective c →tupleCarrier c∈K →a (fun i=>g • c i)=a c)
    (hb : ∀(g:G) c,Function.Injective c →tupleCarrier c∈L →b (fun i=>g • c i)=b c) :
    TupleInvariant G (mixedRelativeTuplePrimitive K L u v a b) := by
  have ha' := normalizeTuplePrimitive_local_invariant K a ha
  have hb' := normalizeTuplePrimitive_local_invariant L b hb
  have hea := extendTupleCochain_invariant K hK (normalizeTuplePrimitive a) ha'
  have heb := extendTupleCochain_invariant L hL (normalizeTuplePrimitive b) hb'
  have heu := relativeTupleCocycle_invariant K hK u (normalizeTuplePrimitive a) hu ha'
  intro g c
  simp only [mixedRelativeTuplePrimitive,tupleCupPrimitive,orderedLocalPrimitive]
  apply congrArg₂ (·+·)
  · exact congrArg₂ (·*·) (hea g (tupleSegment c 0 r (by omega)))
      (hv g (tupleSegment c r (s+1) (by omega)))
  · exact congrArg₂ (·*·)
      (congrArg ((-1:F)^(r+1)*·) (heu g (tupleSegment c 0 (r+1) (by omega))))
      (heb g (tupleSegment c (r+1) s (by omega)))

end AsymptoticSierksma
