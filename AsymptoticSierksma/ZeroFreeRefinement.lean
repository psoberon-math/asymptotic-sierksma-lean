module
public import AsymptoticSierksma.ZeroFreeVertices
public import AsymptoticSierksma.BarycentricIteration

/-!
# Actual centroid refinements inside the zero-free realization

Every vertex at every subdivision stage is an actual barycentric point of
an original zero-free face. Every refined simplex is carried by one such
original face; the point maps are exactly the centroid maps used in the
mesh estimate.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nontrivial C]

/-- The original zero-free complex with its genuine simplex vertex positions. -/
def zeroFreeGeometricComplex (f : RealSimplex I → D → ℝ) :
    FiniteGeometricComplex ((I × C) → ℝ) where
  Vertex := I × C
  finiteVertex := inferInstance
  complex := zeroFreeComplex I C f
  point := fun v => (originalZeroFreeVertex I C D f v).val.val.val

/-- A geometric complex lies in the original zero-free realization, and each
of its simplices is carried by one original closed zero-free face. -/
def IsZeroFreeRefinement (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ)) : Prop :=
  (∀ v, ∃ z : {z : DeletedJoin I C // InZeroFreeRealization I C f z},
    z.val.val.val = K.point v) ∧
  (∀ s ∈ K.complex, ∃ t ∈ zeroFreeComplex I C f,
    ∀ v ∈ s, ∀ a ∉ t, K.point v a = 0)

/-- The actual points underlying a carried complex, with no change to their
ambient coordinates. -/
def refinementVertex (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) (v : K.Vertex) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  Classical.choose (hK.1 v)

theorem refinementVertex_coordinates (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) (v : K.Vertex) :
    (refinementVertex I C D f K hK v).val.val.val = K.point v :=
  Classical.choose_spec (hK.1 v)

theorem isZeroFreeRefinement_original (f : RealSimplex I → D → ℝ) :
    IsZeroFreeRefinement I C D f (zeroFreeGeometricComplex I C D f) := by
  constructor
  · intro v
    exact ⟨originalZeroFreeVertex I C D f v,rfl⟩
  · intro s hs
    exact ⟨s,hs,fun v hv => originalZeroFreeVertex_onFace I C D f s v hv⟩

/-- Actual barycentric subdivision preserves the original zero-free carrier. -/
theorem IsZeroFreeRefinement.subdivide (f : RealSimplex I → D → ℝ)
    (K : FiniteGeometricComplex ((I × C) → ℝ))
    (hK : IsZeroFreeRefinement I C D f K) :
    IsZeroFreeRefinement I C D f K.subdivide := by
  classical
  let x := refinementVertex I C D f K hK
  have hx : ∀ v, (x v).val.val.val = K.point v :=
    refinementVertex_coordinates I C D f K hK
  have hxeq : (fun v => (x v).val.val.val) = K.point := funext hx
  constructor
  · intro s
    obtain ⟨t,ht,hcarry⟩ := hK.2 s.val s.property
    have hsupport : ∀ v ∈ s.val, OnDeletedJoinFace I C t (x v).val := by
      intro v hv a ha
      change (x v).val.val.val a = 0
      rw [hx]
      exact hcarry v hv a ha
    refine ⟨zeroFreeFaceAverage I C f s.val
      ((K.complex.isRelLowerSet_faces s.property).1) x t ht hsupport, ?_⟩
    rw [zeroFreeFaceAverage_eq_faceAverage, hxeq]
    rfl
  · intro s hs
    obtain ⟨u,hu,hmax⟩ := barycentric_chain_has_max K.complex s hs
    obtain ⟨t,ht,hcarry⟩ := hK.2 u.val u.property
    refine ⟨t,ht,?_⟩
    intro v hv a ha
    change faceAverage v.val K.point a = 0
    rw [← hxeq, ← simplexAverage_eq_faceAverage v.val
      ((K.complex.isRelLowerSet_faces v.property).1)]
    exact simplexAverage_outside v.val _ (fun v => (x v).val.val) t
      (fun w hw b hb => by rw [hx]; exact hcarry w (hmax v hv hw) b hb) a ha

/-- All actual iterated subdivisions retain their original closed-face carriers. -/
theorem isZeroFreeRefinement_iterate (f : RealSimplex I → D → ℝ) (r : ℕ) :
    IsZeroFreeRefinement I C D f ((zeroFreeGeometricComplex I C D f).iterate r) := by
  induction r with
  | zero => exact isZeroFreeRefinement_original I C D f
  | succ r ih => exact ih.subdivide I C D f _

/-- Every geometric vertex remains a vertex of its complex. -/
theorem zeroFreeRefinement_singleton (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    {v} ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex := by
  cases r with
  | zero => exact singleton_mem_zeroFreeComplex I C D f v
  | succ r => exact (barycentricSubdivision _).singleton_mem v

/-- An actual centroid refinement with mesh below any prescribed radius exists. -/
theorem exists_zeroFree_refinement_mesh_lt (f : RealSimplex I → D → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r, ∀ s ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex,
      Metric.diam (((zeroFreeGeometricComplex I C D f).iterate r).point ''
        (s : Set ((zeroFreeGeometricComplex I C D f).iterate r).Vertex)) < ε := by
  apply (zeroFreeGeometricComplex I C D f).exists_iterate_mesh_lt
    (Fintype.card I) 1 zero_le_one
  · intro s hs
    exact (deletedJoinFace_card_le I C s hs.1).trans (Nat.le_succ _)
  · intro s hs
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact realSimplex_dist_le_one (originalZeroFreeVertex I C D f v).val.val
      (originalZeroFreeVertex I C D f w).val.val
  · exact hε

end AsymptoticSierksma
