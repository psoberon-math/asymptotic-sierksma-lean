module
public import AsymptoticSierksma.DiscreteVertexStars
public import Mathlib.Analysis.Normed.Module.Convex

/-! Actual closed simplices of the finite geometric refinement, subordinate
to any open cover of the compact zero-free realization. -/
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [Nonempty I] [Nontrivial C]

/-- All points of a refined closed simplex in the actual zero-free realization.
Membership uses the ordinary real convex hull of its embedded vertices. -/
def zeroFreeRefinedClosedFace (f : RealSimplex I → D → ℝ) (r : ℕ)
    (s : Finset ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    Set {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  {z | z.val.val.val ∈ convexHull ℝ
    (((zeroFreeGeometricComplex I C D f).iterate r).point '' (s : Set _))}

theorem refinementVertex_mem_closedFace (f : RealSimplex I → D → ℝ) (r : ℕ)
    (s : Finset ((zeroFreeGeometricComplex I C D f).iterate r).Vertex)
    (v) (hv : v∈s) :
    zeroFreeRefinementVertex I C D f r v ∈ zeroFreeRefinedClosedFace I C D f r s := by
  apply subset_convexHull ℝ
  exact ⟨v,hv,(refinementVertex_coordinates I C D f _ _ v).symm⟩

theorem zeroFreeRefinedClosedFace_nonempty (f : RealSimplex I → D → ℝ) (r : ℕ)
    (s : Finset ((zeroFreeGeometricComplex I C D f).iterate r).Vertex)
    (hs : s∈((zeroFreeGeometricComplex I C D f).iterate r).complex) :
    (zeroFreeRefinedClosedFace I C D f r s).Nonempty := by
  obtain ⟨v,hv⟩ := (((zeroFreeGeometricComplex I C D f).iterate r).complex.isRelLowerSet_faces hs).1
  exact ⟨_,refinementVertex_mem_closedFace I C D f r s v hv⟩

theorem zeroFreeRefinedClosedFace_mono (f : RealSimplex I → D → ℝ) (r : ℕ)
    {s t : Finset ((zeroFreeGeometricComplex I C D f).iterate r).Vertex} (h : s⊆t) :
    zeroFreeRefinedClosedFace I C D f r s ⊆ zeroFreeRefinedClosedFace I C D f r t := by
  intro z hz
  exact convexHull_mono (Set.image_mono h) hz

/-- The diameter estimate holds for the whole closed simplex, not only its vertices. -/
theorem zeroFreeRefinedClosedFace_diam_le (f : RealSimplex I → D → ℝ) (r : ℕ)
    (s : Finset ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    Metric.diam (zeroFreeRefinedClosedFace I C D f r s) ≤
      Metric.diam (((zeroFreeGeometricComplex I C D f).iterate r).point '' (s : Set _)) := by
  let T := ((zeroFreeGeometricComplex I C D f).iterate r).point '' (s : Set _)
  have hT : Bornology.IsBounded T := (s.finite_toSet.image _).isBounded
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro z hz w hw
  change dist z.val.val.val w.val.val.val ≤ _
  have h : dist z.val.val.val w.val.val.val ≤ Metric.diam (convexHull ℝ T) :=
    Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr hT) hz hw
  simpa only [convexHull_diam] using h

/-- Any positive Lebesgue mesh bound is reached by an actual finite centroid
refinement, and every entire closed face then lies in one prescribed cover set. -/
theorem exists_zeroFree_refinement_subordinate {J : Type*}
    (f : RealSimplex I → D → ℝ)
    (U : J → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (ε : ℝ) (hε : 0<ε)
    (hsmall : ∀ S : Set {z : DeletedJoin I C // InZeroFreeRealization I C f z},
      S.Nonempty → Metric.diam S≤ε → ∃j,S⊆U j) :
    ∃r,∀s∈((zeroFreeGeometricComplex I C D f).iterate r).complex,
      ∃j,zeroFreeRefinedClosedFace I C D f r s⊆U j := by
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f ε hε
  refine ⟨r,fun s hs=>hsmall _ (zeroFreeRefinedClosedFace_nonempty I C D f r s hs) ?_⟩
  exact (zeroFreeRefinedClosedFace_diam_le I C D f r s).trans (hr s hs).le

/-- Direct compactness-to-subdivision form for arbitrary open covers. -/
theorem exists_zeroFree_refinement_open_cover {J : Type*}
    (f : RealSimplex I → D → ℝ)
    (U : J → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀j,IsOpen (U j)) (hcover : (⋃j,U j)=Set.univ) :
    ∃r,∀s∈((zeroFreeGeometricComplex I C D f).iterate r).complex,
      ∃j,zeroFreeRefinedClosedFace I C D f r s⊆U j := by
  obtain ⟨ε,hε,hsmall⟩ := CompactSpace.lebesgue_number_lemma U hopen hcover
  exact exists_zeroFree_refinement_subordinate I C D f U ε hε hsmall

end AsymptoticSierksma
