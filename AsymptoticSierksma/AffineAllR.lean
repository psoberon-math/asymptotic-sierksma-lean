module
public import AsymptoticSierksma.AffineDiskGeometricPrimitive
public import AsymptoticSierksma.AffineDiskCriticalSection
public import AsymptoticSierksma.AffineDiskAlignedSides
public import AsymptoticSierksma.AffineDiskPositiveCritical

/-! The finite fixed-direction affine estimate for every number of parts
and every comparison odd prime. All partitions retain the original labels.
The relative primitive used in the count comes from the actual collared
section on a finite grid. -/
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- On a generic critical configuration the concrete fixed-direction section
constructs a primitive for the winding cup on every shifted bad complex. -/
theorem affineDisk_critical_bad_primitive (a r d n q : ℕ) [Fact (2*a+1).Prime] [NeZero r]
    (ha : 0<a) (hp : 2*a+1<r) (hM : affineDiskMovingFactors a d=n+1)
    (hQ : affineDiskFixedFactors a r d=q+1)
    (x : Fin (2*(n+1)+(q+1)+1)→Fin d→ℝ)
    (hbound : ∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w)
    (hskel : ∀z:DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0) :
    AffineDiskGridBadPrimitive r (2*a+1) d (n+1) (q+1) x := by
  classical
  let F := Fin (r-(2*a+1))
  let J := Option (Fin d)
  letI := affineDiskTargetAction (ZMod (2*a+1)) F J
  letI := affineDiskTargetComm (ZMod (2*a+1)) F J
  obtain ⟨eM,eQ,e,halign⟩ := affineDisk_critical_aligned_orders a r d _ _ hM hQ
  obtain ⟨L,hL,hgeom⟩ := exists_affineDisk_critical_grid hp.le x e hbound hskel
  intro t
  let P := affineGridSectionVertex (L:=L) x e t
  obtain ⟨φ,hφ,hδ⟩ := grid_bad_primitive_of_geometric_data (R:=r) (d:=d) a F J ha n q (L+4)
    (by omega) (affineSimplexMap x) t eM eQ P (affineGridSectionVertex_equivariant x e t)
    (affineGridSectionVertex_reduced x e t)
    (fun y hy => (hgeom t y hy).2)
    (fun i b v hv => affineGridSection_aligned_side_sign hL x e eQ halign t v i b hv)
  refine ⟨φ,?_,?_⟩
  · intro σ g
    rw [OrderedJoinFace.vertexWord_translate]
    exact hφ g _
  · intro σ hbad
    exact (listCarryCochain_vertexWord (2*a+1) (n+1) σ).symm.trans (hδ σ hbad)

/-- End-to-end finite affine Sierksma estimate for every comparison odd
prime and every critical labeled affine configuration, including repeats. -/
theorem affine_all_r_sierksma (r p d : ℕ) [Fact p.Prime] [NeZero r]
    (hp : 2<p) (hpr : p≤r) (x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ) :
    p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affine_all_r_of_odd_parameters _ r p d hp hpr x
  intro a R D _ _ ha hR y
  apply affineDisk_count_of_positive_grid_primitives a R D ha hR _ y
  intro n q hlt hM hQ z hb hs
  exact affineDisk_critical_bad_primitive a R D n q ha hlt hM hQ z hb hs
end AsymptoticSierksma
