module
public import AsymptoticSierksma.AffineDiskGridSectionZeroFree
public import AsymptoticSierksma.AffineDiskGridSectionAction
public import AsymptoticSierksma.AffineDiskColorTransport
public import AsymptoticSierksma.AffineDiskCritical
public import AsymptoticSierksma.AffineDiskGridEquivariant
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- A simultaneous choice of the moving character order, fixed coordinate
order, and fixed space coordinates in the positive successor dimensions. -/
theorem affineDisk_critical_aligned_orders (a r d M Q : ℕ) [Fact (2*a+1).Prime]
    (hM : affineDiskMovingFactors a d = M) (hQ : affineDiskFixedFactors a r d = Q) :
    ∃ (eM : Fin M ≃ Option (Fin d) × CharacterIndex (2*a+1) 1 a)
      (eQ : Fin Q ≃ Option (Fin d) × Fin (r-(2*a+1)))
      (e : (Fin Q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod (2*a+1)) (Fin (r-(2*a+1))) (Option (Fin d))),
      ∀ v i,(e v).val (Sum.inr (eQ i).2,(eQ i).1)=v i := by
  subst M Q
  exact ⟨affineDiskMovingOrder a d, affineDiskFixedOrder a r d, affineDiskFixedCoordinates _ _ _,
    affineDiskFixedOrder_entry a r d⟩

/-- Each point of a closed face lies in the reduced representation since
all vertex values do. The same face excludes zero by the shell calculation. -/
theorem affineGridSection_carrier_conditions {L m q r p d : ℕ} [NeZero p]
    {D F : Type*} [Fintype F] [Fintype D] (x : Fin (m+q+1) → D → ℝ)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1) → ZMod p)
    (hface : ∀s∈affineGridBadComplex (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q,
      0∉convexHull ℝ (affineGridSectionVertex (L:=L) x e t '' (s : Set _))) :
    letI := affineDiskTargetAction (ZMod p) F (Option D)
    letI := affineDiskTargetComm (ZMod p) F (Option D)
    let K := affineBadGridEquivariant (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q
      (affineGridSectionVertex (L:=L) x e t) (affineGridSectionVertex_equivariant x e t)
    ∀ y∈finiteGeometricCarrier K.geometry,
      y∈affineEuclideanReducedSpace (ZMod p⊕F) (Option D) ∧ y≠0 := by
  intro K y hy
  obtain ⟨⟨s,hs⟩,hc⟩ := Set.mem_iUnion.mp hy
  refine ⟨?_,fun hz => hface s hs (hz ▸ hc)⟩
  apply convexHull_min _ (affineEuclideanReducedSpace (ZMod p⊕F) (Option D)).convex hc
  rintro _ ⟨v,_,rfl⟩
  exact affineGridSectionVertex_reduced x e t v

/-- Critical generic configurations provide a single concrete grid whose
entire closed bad carrier avoids zero for every independent shift. -/
theorem exists_affineDisk_critical_grid {m q p r d : ℕ} [NeZero p] [NeZero r] (hp : p≤r)
    (x : Fin (m+q+1) → Fin d → ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))
    (hbounded : ∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w)
    (hskeleton : ∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0) :
    letI := affineDiskTargetAction (ZMod p) (Fin (r-p)) (Option (Fin d))
    letI := affineDiskTargetComm (ZMod p) (Fin (r-p)) (Option (Fin d))
    ∃ L : ℕ,0<L ∧ ∀ t : Fin (m+q+1)→ZMod p,
      let K := affineBadGridEquivariant (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q
        (affineGridSectionVertex (L:=L) x e t) (affineGridSectionVertex_equivariant x e t)
      ∀y∈finiteGeometricCarrier K.geometry,
        y∈affineEuclideanReducedSpace (ZMod p⊕Fin (r-p)) (Option (Fin d)) ∧ y≠0 := by
  let colors := affineDiskColorEquivFin p r hp
  obtain ⟨L,hL,h⟩ := exists_affineGridSection_zeroFree x hbounded
    (affine_properSkeleton_zeroFree_colorEquiv x colors hskeleton) colors e
  exact ⟨L,hL,fun t => affineGridSection_carrier_conditions x e t (h L le_rfl t)⟩

end AsymptoticSierksma
