module
public import AsymptoticSierksma.DiscreteVertexStars

/-! A single finite refinement adapted simultaneously to all local charts. -/
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
section Metric
variable {V X : Type*} [PseudoMetricSpace X]

/-- Union of the discrete stars of all vertices of one simplex. -/
def simplexVertexStar (K : PreAbstractSimplicialComplex V) (x : V→X) (s : Finset V) : Set X :=
  ⋃v∈s,discreteVertexStar K x v

theorem simplexVertexStar_nonempty (K : PreAbstractSimplicialComplex V) (x : V→X)
    (s : Finset V) (hs : s∈K) : (simplexVertexStar K x s).Nonempty := by
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  exact ⟨x v,Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,⟨s,hs,hv,v,hv,rfl⟩⟩⟩⟩

/-- Each point of the union is within twice the mesh of any fixed face vertex. -/
theorem simplexVertexStar_dist_le (K : PreAbstractSimplicialComplex V) (x : V→X)
    (D : ℝ) (hmesh : ∀s∈K,Metric.diam (x '' (s : Set V))≤D)
    (s : Finset V) (hs : s∈K) (v : V) (hv : v∈s)
    (z : X) (hz : z∈simplexVertexStar K x s) : dist z (x v)≤2*D := by
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hu,hz⟩ := Set.mem_iUnion.mp hu
  have hzu := discreteVertexStar_dist_le K x D hmesh u z hz
  have huv := (Metric.dist_le_diam_of_mem ((s.finite_toSet.image x).isBounded)
    (Set.mem_image_of_mem x hu) (Set.mem_image_of_mem x hv)).trans (hmesh s hs)
  have ht := dist_triangle z (x u) (x v)
  linarith

/-- The union has diameter at most four times the mesh. -/
theorem simplexVertexStar_diam_le (K : PreAbstractSimplicialComplex V) (x : V→X)
    (D : ℝ) (hD : 0≤D) (hmesh : ∀s∈K,Metric.diam (x '' (s : Set V))≤D)
    (s : Finset V) (hs : s∈K) : Metric.diam (simplexVertexStar K x s)≤4*D := by
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro z hz w hw
  have hz' := simplexVertexStar_dist_le K x D hmesh s hs v hv z hz
  have hw' := simplexVertexStar_dist_le K x D hmesh s hs v hv w hw
  have ht := dist_triangle z (x v) w
  rw [dist_comm (x v) w] at ht
  linarith
end Metric

section Actual
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [Nonempty I] [Nontrivial C]

/-- Every face of one actual finite refinement has all its vertex stars in
one cover member. The cover can index both a character and a polygon star. -/
theorem exists_zeroFree_refinement_simplexStars {J : Type*}
    (f : RealSimplex I→D→ℝ)
    (U : J→Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀j,IsOpen (U j)) (hcover : (⋃j,U j)=Set.univ) :
    ∃r,∀s∈((zeroFreeGeometricComplex I C D f).iterate r).complex,
      ∃j,∀v∈s,discreteVertexStar ((zeroFreeGeometricComplex I C D f).iterate r).complex
        (zeroFreeRefinementVertex I C D f r) v⊆U j := by
  obtain ⟨ε,hε,hsmall⟩ := CompactSpace.lebesgue_number_lemma U hopen hcover
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/4) (by positivity)
  let K := (zeroFreeGeometricComplex I C D f).iterate r
  let x := zeroFreeRefinementVertex I C D f r
  have hmesh : ∀s∈K.complex,Metric.diam (x '' (s : Set K.Vertex))≤ε/4 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [zeroFreeRefinementVertex_dist]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hr s hs).le
  refine ⟨r,?_⟩
  intro s hs
  have hdiam : Metric.diam (simplexVertexStar K.complex x s)≤ε := by
    convert simplexVertexStar_diam_le K.complex x (ε/4) (by positivity) hmesh s hs using 1
    ring
  obtain ⟨j,hj⟩ := hsmall _ (simplexVertexStar_nonempty K.complex x s hs) hdiam
  refine ⟨j,fun v hv z hz=>hj ?_⟩
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩
end Actual
end AsymptoticSierksma
