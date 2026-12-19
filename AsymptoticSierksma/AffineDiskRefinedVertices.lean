module
public import AsymptoticSierksma.AffineDiskRefinement
public import AsymptoticSierksma.EquivariantRefinement
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- Starting with the first subdivision removes all unused original
vertices; every later vertex has a literal point in the original carrier. -/
theorem equivariant_iterate_vertex_mem_carrier (K : EquivariantGeometricComplex G E)
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex) :
    (K.iterate (r+1)).geometry.point v∈finiteGeometricCarrier K.geometry := by
  have h := iterate_closedFace_carrier K.geometry r
  rw [←K.iterate_geometry r] at h
  obtain ⟨t,ht,hcarry⟩ := h v.val v.property
  apply Set.mem_iUnion.mpr
  refine ⟨⟨t,ht⟩,hcarry ?_⟩
  exact faceAverage_mem_hull v.val
    (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    (K.iterate r).geometry.point

/-- Original face freeness gives freeness of all vertices after the first
actual subdivision, including vertices unused by later top-dimensional cells. -/
theorem equivariant_iterate_vertex_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀(g:G) s,s∈K.geometry.complex→g • s=s→g=1)
    (r : ℕ) (g : G) (v : (K.iterate (r+1)).geometry.Vertex) (hv : g • v=v) : g=1 := by
  apply K.iterate_face_free hfree r g v.val v.property
  exact congrArg Subtype.val hv

theorem equivariant_subdivide_iterate (K : EquivariantGeometricComplex G E) (r : ℕ) :
    K.subdivide.iterate r=K.iterate (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg EquivariantGeometricComplex.subdivide ih

theorem finiteGeometricCarrier_subdivide_subset (K : FiniteGeometricComplex E) :
    finiteGeometricCarrier K.subdivide⊆finiteGeometricCarrier K := by
  intro x hx
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t,ht,hcarry⟩ := iterate_closedFace_carrier K 1 s.val s.property
  exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hcarry hs⟩

end AsymptoticSierksma
