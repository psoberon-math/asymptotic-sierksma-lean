module
public import AsymptoticSierksma.AffineDiskRanks
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.UniformSpace.HeineCantor
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual closed realization of a finite point complex. -/
def finiteGeometricCarrier (K : FiniteGeometricComplex E) : Set E :=
  ⋃s : {s : Finset K.Vertex //s∈K.complex}, convexHull ℝ (K.point '' (s.val : Set K.Vertex))

theorem finiteGeometricCarrier_compact (K : FiniteGeometricComplex E) :
    IsCompact (finiteGeometricCarrier K) := by
  classical
  exact isCompact_iUnion (fun s => (s.val.finite_toSet.image K.point).isCompact_convexHull ℝ)

theorem faceAverage_mem_hull {V : Type*} (s : Finset V) (hs : s.Nonempty) (x : V→E) :
    faceAverage s x∈convexHull ℝ (x '' (s : Set V)) := by
  have h := s.centerMass_mem_convexHull (w := fun _ => (1:ℝ)) (fun _ _ => by norm_num)
    (by simpa using (show (0:ℝ)<s.card from by exact_mod_cast hs.card_pos))
    (fun i hi => Set.mem_image_of_mem x hi)
  simpa only [faceAverage,Finset.centerMass,Finset.sum_const,smul_eq_mul,one_smul,nsmul_eq_mul,mul_one]
    using h

/-- Every refined closed simplex lies in one original closed simplex.
This is proved for the actual centroid coordinates through every iteration. -/
theorem iterate_closedFace_carrier (K : FiniteGeometricComplex E) :
    ∀r,∀s∈(K.iterate r).complex, ∃t∈K.complex,
      convexHull ℝ ((K.iterate r).point '' (s : Set (K.iterate r).Vertex)) ⊆
        convexHull ℝ (K.point '' (t : Set K.Vertex)) := by
  intro r
  induction r with
  | zero => intro s hs;exact ⟨s,hs,Set.Subset.refl _⟩
  | succ r ih =>
    intro s hs
    obtain ⟨u,hu,hmax⟩ := barycentric_chain_has_max (K.iterate r).complex s hs
    obtain ⟨t,ht,hcarry⟩ := ih u.val u.property
    refine ⟨t,ht,Set.Subset.trans ?_ hcarry⟩
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro z ⟨v,hv,rfl⟩
    exact (convexHull_mono (Set.image_mono (hmax v hv)))
      (faceAverage_mem_hull v.val (((K.iterate r).complex.isRelLowerSet_faces v.property).1)
        (K.iterate r).point)

/-- Radial projection is continuous on any set avoiding the origin. -/
theorem continuousOn_radial {S : Set E} (hzero : ∀z∈S,z≠0) :
    ContinuousOn (NormedSpace.normalize : E→E) S := by
  apply ContinuousOn.smul
  · exact continuous_norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr (hzero z hz))
  · exact continuousOn_id

/-- Actual finite refinements make all active radial boundary vertices close
to the radial direction of every point of their whole closed simplex. -/
theorem exists_iterate_radial_fine (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀s∈K.complex,s.card≤N+1)
    (hmesh : ∀s∈K.complex,Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (hzero : ∀z∈finiteGeometricCarrier K,z≠0)
    (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈(K.iterate r).complex,∀y∈convexHull ℝ
      ((K.iterate r).point '' (s : Set (K.iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y) (NormedSpace.normalize ((K.iterate r).point v))<ε := by
  have huc := (finiteGeometricCarrier_compact K).uniformContinuousOn_of_continuous
    (continuousOn_radial hzero)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨r,hr⟩ := K.exists_iterate_mesh_lt N D hD hcard hmesh δ hδ
  refine ⟨r,?_⟩
  intro s hs y hy v hv
  obtain ⟨t,ht,hcarry⟩ := iterate_closedFace_carrier K r s hs
  have hmem (z : E) (hz : z∈convexHull ℝ
      ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))) : z∈finiteGeometricCarrier K :=
    Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hcarry hz⟩
  have hvh := subset_convexHull ℝ ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))
    (Set.mem_image_of_mem (K.iterate r).point hv)
  apply hclose y (hmem y hy) ((K.iterate r).point v) (hmem _ hvh)
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr ((s.finite_toSet.image (K.iterate r).point).isBounded)) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt (hr s hs)

end AsymptoticSierksma
