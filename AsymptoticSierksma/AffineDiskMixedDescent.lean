module
public import AsymptoticSierksma.AffineDiskMixedChartPrimitive
public import AsymptoticSierksma.AffineMixedNaturality
public import AsymptoticSierksma.IteratedRelativePrimitive
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E:Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The actual moving/fixed chart construction descends through an arbitrary
genuine centroid refinement, retaining each literal cube side. All local
primitives, signed subdivision maps, and homotopy corrections are constructed. -/
theorem exists_affine_mixed_descended_primitive
    (a k n q:ℕ) [Fact (2*a+1).Prime] (ha:0<a)
    (F J:Type*) [Fintype F]
    (K:EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback:BarycentricVertex K.geometry.complex)
    (hfree:∀(g:G) s,s∈K.geometry.complex →g • s=s →g=1)
    (r:ℕ)
    (C:Fin (n+1)→PreAbstractSimplicialComplex (K.iterate r).geometry.Vertex)
    (hCsub:∀j s,s∈C j →s∈(K.iterate r).geometry.complex)
    (hC:∀j (g:G) s,s∈C j →g • s∈C j)
    (χ:Fin (n+1)→G→ZMod (2*a+1))
    (label:Fin (n+1)→K.geometry.Vertex→ZMod (2*a+1))
    (hlabel:∀j g v,label j (g • v)=label j v+χ j g)
    (sel:Fin (n+1)→(K.iterate r).geometry.Vertex→ZMod (2*a+1))
    (hsel:∀j s,s∈C j →s.image (sel j)∈polygonComplex (2*a+1))
    (hseleq:∀j g v,sel j (g • v)=sel j v+χ j g)
    (index:Fin (q+1)→J×F) (b:Fin (q+1)→K.geometry.Vertex→ZMod (2*a+1))
    (hb:∀(g:G) i v,b i (g • v)=b i v)
    (A:(K.iterate r).geometry.Vertex→AffinePartialTarget (2*a+1) k F J)
    (shift:G→Fin k→ZMod (2*a+1))
    (hA:∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v))
    (hcover:∀s∈(K.iterate r).geometry.complex,
      (∃j,s∈C j) ∨ s∈affineFixedChartComplex a k F J q index
        (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)))
    (B:Fin (q+1)×Bool→Set K.geometry.Vertex)
    (hbB:∀j s v,v∈B (j,s) →b j v=affineFixedSignValue s)
    (hAB:∀j s v,v∈iteratedSideCarrier K (B (j,s)) r →
      ∃κ:ℝ,0<κ ∧ (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ) :
    ∃Φ:OrderedListChain K.geometry.Vertex→ₗ[ℤ]ZMod (2*a+1),
      (∀(g:G) z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      (∀z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)+1) →
        evalListCochain (affineMixedListReference (2*a+1) n q label b) z=
          Φ (orderedListBoundary K.geometry.Vertex z)) ∧
      ∀j s z,z∈orderedComplexChains K.geometry.complex ((2*n+2)+(q+1)) →
        z∈orderedListSupported K.geometry.Vertex ((2*n+2)+(q+1)) (B (j,s)) →Φ z=0 := by
  classical
  obtain ⟨L,hLm,hLe⟩:=exists_iteratedCarrierSelectors K hfree
  let l:=iteratedCarrierSelector K L r
  have hl:∀(g:G) v,l (g • v)=g • l v:=iteratedCarrierSelector_equivariant K L hLe r
  have hne:=((K.iterate r).geometry.complex.isRelLowerSet_faces
    (iteratedCellFallback K fallback r).property).1
  letI:Nonempty (K.iterate r).geometry.Vertex:=⟨hne.choose⟩
  have hCfree:∀j (g:G) s,s∈C j →g • s=s →g=1:=fun j g s hs he=>
    K.iterate_face_free hfree r g s (hCsub j s hs) he
  have hlabel':∀j g v,label j (l (g • v))=label j (l v)+χ j g:=by
    intro j g v
    rw [hl,hlabel]
  have hb':∀(g:G) i v,b i (l (g • v))=b i (l v):=by
    intro g i v
    rw [hl,hb]
  obtain ⟨P,hPi,hP,hPB⟩:=exists_affine_mixed_chart_primitive a k n q ha F J C hC hCfree
    χ (fun j v=>label j (l v)) sel hlabel' hsel hseleq index
    (fun i v=>b i (l v)) A shift hb' hA
  obtain ⟨Φ,hΦi,hΦ,hΦB⟩:=exists_iterated_relative_list_primitive K fallback L hLm hLe r
    ((2*n+2)+(q+1)) (affineMixedListReference (2*a+1) n q label b)
    (affineMixedListReference_comp_boundary (2*a+1) n q label b)
    (affineMixedListReference_invariant (2*a+1) n q χ label b hlabel hb)
    P hPi (by
      intro w hw hcell
      rw [affineMixedListReference_map]
      apply hP w (by omega) hcell.1
      rcases hcell.2 with he | hface
      · have hn:=hw
        simp [he] at hn
      · exact hcover _ (by convert hface using 1 <;> ext v <;> simp))
    B (by
      rintro ⟨j,s⟩ w hw
      apply tupleListCochain_zero_on_set _ (B (j,s)) _ w hw
      intro c hc
      change _ * affineCoordinateCup (q+1) b (tupleSegment c (2*n+2) (q+1) (by omega))=0
      apply mul_eq_zero.mpr
      right
      exact affineCoordinateCup_zero_on_face q b j (B (j,s)) (affineFixedSignValue s)
        (hbB j s) (tupleSegment c (2*n+2) (q+1) (by omega)) (fun i=>hc _)) (by
      rintro ⟨j,s⟩ w hw
      apply hPB j (iteratedSideCarrier K (B (j,s)) r) s _ (hAB j s) w hw
      intro v hv
      exact hbB j s (l v) (iteratedCarrierSelector_side K L hLm (B (j,s)) r v hv))
  exact ⟨Φ,hΦi,hΦ,fun j s=>hΦB (j,s)⟩

end AsymptoticSierksma
