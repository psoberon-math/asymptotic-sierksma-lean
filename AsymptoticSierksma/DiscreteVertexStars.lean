module
public import AsymptoticSierksma.FiniteStarApproximation
public import AsymptoticSierksma.ZeroFreeRefinement

/-!
# Fine discrete vertex stars and genuine simplicial star selection

Only the embedded vertices of a star are needed: any simplex supplies a
common embedded vertex to all its vertex stars. Their diameters are at most
twice the mesh. Combined with actual centroid refinement, this produces a
finite simplicial approximation on a genuine subdivision of the zero-free
complex, without assuming the existence of a refinement.
-/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
section Metric
variable {V X : Type*} [PseudoMetricSpace X]

/-- Embedded vertices that share a simplex with the given vertex. -/
def discreteVertexStar (K : PreAbstractSimplicialComplex V) (x : V → X) (v : V) : Set X :=
  {z | ∃ s ∈ K, v ∈ s ∧ ∃ u ∈ s, z = x u}

theorem discreteVertexStar_nonempty (K : PreAbstractSimplicialComplex V) (x : V → X)
    (hv : ∀ v, {v} ∈ K) (v : V) : (discreteVertexStar K x v).Nonempty := by
  classical
  exact ⟨x v,{v},hv v,Finset.mem_singleton_self v,v,Finset.mem_singleton_self v,rfl⟩

theorem discreteVertexStars_common (K : PreAbstractSimplicialComplex V) (x : V → X)
    (s : Finset V) (hs : s ∈ K) : ∃ z, ∀ v ∈ s, z ∈ discreteVertexStar K x v := by
  obtain ⟨u,hu⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨x u,fun v hv => ⟨s,hs,hv,u,hu,rfl⟩⟩

/-- Each point of a discrete vertex star lies within one mesh of its center. -/
theorem discreteVertexStar_dist_le (K : PreAbstractSimplicialComplex V) (x : V → X)
    (D : ℝ) (hmesh : ∀ s ∈ K, Metric.diam (x '' (s : Set V)) ≤ D)
    (v : V) (z : X) (hz : z ∈ discreteVertexStar K x v) : dist z (x v) ≤ D := by
  obtain ⟨s,hs,hv,u,hu,rfl⟩ := hz
  exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image x).isBounded)
    ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩).trans (hmesh s hs)

/-- The diameter of a discrete vertex star is at most twice the simplex mesh. -/
theorem discreteVertexStar_diam_le (K : PreAbstractSimplicialComplex V) (x : V → X)
    (D : ℝ) (hD : 0 ≤ D) (hmesh : ∀ s ∈ K, Metric.diam (x '' (s : Set V)) ≤ D)
    (v : V) : Metric.diam (discreteVertexStar K x v) ≤ 2 * D := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro z hz w hw
  have hz' := discreteVertexStar_dist_le K x D hmesh v z hz
  have hw' := discreteVertexStar_dist_le K x D hmesh v w hw
  have ht := dist_triangle z (x v) w
  rw [dist_comm (x v) w] at ht
  linarith

end Metric

section Actual
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [Nonempty I] [Nontrivial C]
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- The actual map from the vertices of an iterated centroid refinement into
the compact original zero-free realization. -/
def zeroFreeRefinementVertex (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  refinementVertex I C D f ((zeroFreeGeometricComplex I C D f).iterate r)
    (isZeroFreeRefinement_iterate I C D f r)

/-- Passing from ambient coordinates to their subtype changes no distances. -/
theorem zeroFreeRefinementVertex_dist (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v w : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex) :
    dist (zeroFreeRefinementVertex I C D f r v) (zeroFreeRefinementVertex I C D f r w) =
      dist (((zeroFreeGeometricComplex I C D f).iterate r).point v)
        (((zeroFreeGeometricComplex I C D f).iterate r).point w) := by
  change dist ((zeroFreeRefinementVertex I C D f r v).val.val.val)
    ((zeroFreeRefinementVertex I C D f r w).val.val.val) = _
  rw [show (zeroFreeRefinementVertex I C D f r v).val.val.val = _ from
    refinementVertex_coordinates I C D f _ _ v,
    show (zeroFreeRefinementVertex I C D f r w).val.val.val = _ from
    refinementVertex_coordinates I C D f _ _ w]

/-- Uniformly fine actual refinements admit a genuine finite simplicial
selector into the explicit join-of-boundaries target. -/
theorem exists_zeroFree_simplicial_approximation (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) :
    ∃ r, ∃ a : ((zeroFreeGeometricComplex I C D f).iterate r).Vertex → Option D × C,
      (∀ v, discreteVertexStar ((zeroFreeGeometricComplex I C D f).iterate r).complex
        (zeroFreeRefinementVertex I C D f r) v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
      ∀ s ∈ ((zeroFreeGeometricComplex I C D f).iterate r).complex,
        s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := exists_zeroFree_star_mesh C I D f hf
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε / 2) (by positivity)
  let K := (zeroFreeGeometricComplex I C D f).iterate r
  let x := zeroFreeRefinementVertex I C D f r
  have hmesh : ∀ s ∈ K.complex, Metric.diam (x '' (s : Set K.Vertex)) ≤ ε / 2 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [zeroFreeRefinementVertex_dist]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hr s hs).le
  have hne : ∀ v, (discreteVertexStar K.complex x v).Nonempty :=
    discreteVertexStar_nonempty _ _ (zeroFreeRefinement_singleton I C D f r)
  have hd : ∀ v, Metric.diam (discreteVertexStar K.complex x v) ≤ ε := by
    intro v
    convert discreteVertexStar_diam_le K.complex x (ε/2) (by positivity) hmesh v using 1
    ring
  choose a ha using fun v => hsmall (discreteVertexStar K.complex x v) (hne v) (hd v)
  refine ⟨r,a,ha,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := discreteVertexStars_common K.complex x s hs
  exact boundary_face_of_common_star C I D f s (K.complex.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end Actual
end AsymptoticSierksma
