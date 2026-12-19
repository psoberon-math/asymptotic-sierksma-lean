module
public import AsymptoticSierksma.AffineDiskMovingChartPrimitive
public import AsymptoticSierksma.MixedRelativeList
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The fixed reference vanishes on each literal cube side. -/
theorem affineCoordinateCup_zero_on_face {F V : Type*} [Field F]
    (q:ℕ) (b:Fin (q+1)→V→F) (j:Fin (q+1)) (B:Set V) (value:F)
    (hb:∀v∈B,b j v=value) (c:Fin (q+2)→V) (hc:∀i,c i∈B) :
    affineCoordinateCup (q+1) b c=0 := by
  unfold affineCoordinateCup
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hb _ (hc j.succ),hb _ (hc j.castSucc),sub_self]

/-- The actual moving-polygon and fixed-sign charts construct a single
invariant primitive for the mixed product. The boundary condition is literal
inward target coordinates, not an assumed relative cohomology class. -/
theorem exists_affine_mixed_chart_primitive {G V : Type*}
    [Group G] [MulAction G V] [Fintype V] [Nonempty V] [DecidableEq V]
    (a k n q:ℕ) [Fact (2*a+1).Prime] (ha:0<a)
    (F J:Type*) [Fintype F]
    (K:Fin (n+1)→PreAbstractSimplicialComplex V)
    (hK:∀j (g:G) s,s∈K j →g • s∈K j)
    (hfree:∀j (g:G) s,s∈K j →g • s=s →g=1)
    (χ:Fin (n+1)→G→ZMod (2*a+1)) (label sel:Fin (n+1)→V→ZMod (2*a+1))
    (hlabel:∀j g v,label j (g • v)=label j v+χ j g)
    (hsel:∀j s,s∈K j →s.image (sel j)∈polygonComplex (2*a+1))
    (hseleq:∀j g v,sel j (g • v)=sel j v+χ j g)
    (index:Fin (q+1)→J×F) (b:Fin (q+1)→V→ZMod (2*a+1))
    (A:V→AffinePartialTarget (2*a+1) k F J) (shift:G→Fin k→ZMod (2*a+1))
    (hb:∀(g:G) i v,b i (g • v)=b i v)
    (hA:∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v)) :
    let L:=affineFixedChartComplex a k F J q index
      (fun i v=>affineFixedTargetLabel a k F J (index i) (A v))
    ∃P:List V→ZMod (2*a+1),
      (∀(g:G) l,P (l.map (g • ·))=P l) ∧
      (∀l,l.length=(2*n+1)+q+3 →l.Nodup →
        (l.toFinset∈finiteChartUnion K ∨ l.toFinset∈L) →
        evalListCochain P (orderedListBoundaryWord l)=
          tupleListCochain ((2*n+2)+(q+1)+1)
            (tupleCup (affineMovingTupleProduct (2*a+1) n label) (affineCoordinateCup (q+1) b)) l) ∧
      ∀(j:Fin (q+1)) (B:Set V) (s:Bool),
        (∀v∈B,b j v=affineFixedSignValue s) →
        (∀v∈B,∃κ:ℝ,0<κ ∧
          (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ) →
        ∀l,(∀v∈l,v∈B) →P l=0 := by
  intro L
  obtain ⟨α,hαinv,hα⟩:=exists_affine_moving_chart_tuple_primitive (2*a+1) n (by omega)
    K hK hfree χ label sel hlabel hsel hseleq
  let β:=affineFixedTargetPrimitive a k F J q index b A
  let u:=affineMovingTupleProduct (2*a+1) n label
  let v:=affineCoordinateCup (q+1) b
  have hL : ∀(g:G) s,s∈L →g • s∈L := by
    apply affineFixedChartComplex_smul a k F J q index _
    intro g i w
    rw [hA,affineFixedTargetLabel_translate]
  have hβ : ∀c,Function.Injective c →tupleCarrier c∈L →
      tupleCoboundary (ZMod (2*a+1)) V q β c=v c := by
    intro c _ hc
    exact affineFixedPrimitive_boundary_on_complex a k F J q index b
      (fun i w=>affineFixedTargetLabel a k F J (index i) (A w)) c hc
  have hβinv:=affineFixedTargetPrimitive_invariant a k F J q index b A shift hb hA
  refine ⟨mixedRelativeListPrimitive (finiteChartUnion K) L u v α β,?_,?_,?_⟩
  · exact mixedRelativeListPrimitive_invariant (finiteChartUnion K) L
      (finiteChartUnion_stable K hK) hL u v α β
      (affineMovingTupleProduct_invariant (2*a+1) n χ label hlabel)
      (affineCoordinateCup_invariant (q+1) b hb)
      (fun g c _ _=>hαinv g c) (fun g c _ _=>hβinv g c)
  · intro l hl hnd hcover
    exact mixedRelativeListPrimitive_boundary (finiteChartUnion K) L u v α β
      (affineMovingTupleProduct_closed (2*a+1) n label) (affineCoordinateCup_closed (q+1) b)
      hα hβ l hl hnd hcover
  · intro j B s hbB hAB l hl
    exact mixedRelativeListPrimitive_zero_on (finiteChartUnion K) L u v α β B
      (affineCoordinateCup_zero_on_face q b j B (affineFixedSignValue s) hbB)
      (affineFixedTargetPrimitive_relative_face a k F J q index b A j B s hbB hAB) l hl

end AsymptoticSierksma
