module
public import AsymptoticSierksma.AffineDiskMinimum
public import AsymptoticSierksma.AffineDiskSimplexImage
@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- The boundary section is the actual affine combination of the actual
nonpositive-score orbit choices, with all independent shifts included. -/
def affineDiskBoundarySection {J I C F D : Type*}
    [Fintype J] [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (pos : J ↪ I)
    (v : J → affineEuclideanFixedSpace C F (Option D)) (a : J → C) (t : I → C)
    (weight : RealSimplex J) : EuclideanSpace ℝ ((C ⊕ F) × Option D) :=
  ∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j)
    (affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j)))

/-- Actual proper-skeleton zero-freeness supplies one positive boundary mesh
threshold. Every selected proper simplex and every independent shift then
admits the required nonzero straight homotopy to the inward unit direction. -/
theorem exists_affineDisk_selected_boundary_mesh {J I C F D : Type*}
    [Fintype J] [Fintype I] [Nonempty I] [Fintype C] [AddGroup C]
    [Fintype F] [Fintype D]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I (C ⊕ F),(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I (C ⊕ F) D (affineSimplexMap x) z≠0)
    (hcard : Fintype.card J<Fintype.card I) :
    ∃ε : ℝ,0<ε ∧ ∀(pos : J ↪ I)
      (v : J → affineEuclideanFixedSpace C F (Option D)) (a : J → C) (t : I → C)
      (weight : RealSimplex J) (y : EuclideanSpace ℝ ((C ⊕ F) × Option D)),
      ‖y‖=1 → (∀j,‖y-(v j).val‖≤ε) → ∀s : ℝ,s∈Set.Icc 0 1 →
        (1-s) • affineDiskBoundarySection x pos v a t weight + s • (-y)≠0 := by
  obtain ⟨δ,ε,hδ,hε,hsmall,hM,hmin⟩ := exists_affineDisk_mesh_constants x hzero
  refine ⟨ε,hε,?_⟩
  intro pos v a t weight y hy hmesh s hs
  let color := fun j=>affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j))
  let z := affineDiskSimplexImage pos color weight
  have hz : z∈affineProperSkeleton I (C ⊕ F) :=
    affineDiskSimplexImage_proper pos color weight hcard
  have he : affineDiskBoundarySection x pos v a t weight=affineSarkariaEuclideanMap x z :=
    (affineDiskSimplexImage_section x pos color weight).symm
  apply affineDisk_boundary_homotopy_ne_zero _ y δ (affineSarkariaVertexBound (C:=C⊕F) x) ε
    hy (by rw [he];exact hmin z hz) hsmall ?_ s hs
  exact affineDisk_selected_boundary_estimate x Finset.univ pos v a t weight.val y
    (affineSarkariaVertexBound (C:=C⊕F) x) ε
    (fun j _=>weight.property.1 j) weight.property.2 (fun j _ c=>hM (pos j) c)
    (fun j _=>hmesh j)

end AsymptoticSierksma
