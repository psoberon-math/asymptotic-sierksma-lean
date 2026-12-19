module
public import AsymptoticSierksma.AffineDiskRefinement
public import AsymptoticSierksma.SimplexStarCovers
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem FiniteGeometricComplex.exists_positive_iterate_mesh_lt (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r, 0<r ∧ ∀ s ∈ (K.iterate r).complex,
      Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))<ε := by
  have hq0 : 0≤(N:ℝ)/(N+1) := by positivity
  have hq1 : (N:ℝ)/(N+1)<1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hlim : Filter.Tendsto (fun r : ℕ => ((N:ℝ)/(N+1))^r*D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  have hev : ∀ᶠ r : ℕ in Filter.atTop, ((N:ℝ)/(N+1))^r*D<ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨r,hr,hpos⟩ := (hev.and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨r,hpos,fun s hs => ((K.iterate_card_mesh N D hD hcard hmesh r).2 s hs).trans_lt hr⟩
/-- A common actual centroid subdivision subordinate to any open cover of
the original finite union of closed simplices. Unused vertices are allowed. -/
theorem finiteGeometricCarrier_refine_stars_pos {J : Type*} (K : FiniteGeometricComplex E)
    (U : J → Set E) (hop : ∀ j, IsOpen (U j)) (hc : finiteGeometricCarrier K ⊆ ⋃ j, U j) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ U j := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := lebesgue_number_lemma_of_metric (finiteGeometricCarrier_compact K) hop hc
  let T := Set.range K.point
  have hT : Bornology.IsBounded T := (Set.finite_range K.point).isBounded
  obtain ⟨r,hpos,hr⟩ := K.exists_positive_iterate_mesh_lt (Fintype.card K.Vertex) (Metric.diam T)
    Metric.diam_nonneg (fun s _ => (Finset.card_le_univ s).trans (Nat.le_succ _))
    (fun s _ => Metric.diam_mono (Set.image_subset_range K.point _) hT) (ε/4) (by positivity)
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨w,hw⟩ := ((K.iterate r).complex.isRelLowerSet_faces hs).1
  obtain ⟨t,ht,hsub⟩ := iterate_closedFace_carrier K r s hs
  have hmem : (K.iterate r).point w ∈ finiteGeometricCarrier K :=
    Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hsub (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hw))⟩
  obtain ⟨j,hj⟩ := hsmall _ hmem
  refine ⟨j,?_⟩
  intro v hv z hz
  apply hj
  have hdist := simplexVertexStar_dist_le (K.iterate r).complex (K.iterate r).point (ε/4)
    (fun a ha => (hr a ha).le) s hs w hw z (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩)
  change dist z _ < ε
  linarith

/-- A common actual centroid subdivision subordinate to any open cover of
the original finite union of closed simplices. Unused vertices are allowed. -/
theorem finiteGeometricCarrier_refine_stars {J : Type*} (K : FiniteGeometricComplex E)
    (U : J → Set E) (hop : ∀ j, IsOpen (U j)) (hc : finiteGeometricCarrier K ⊆ ⋃ j, U j) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ U j := by
  obtain ⟨r,_,hr⟩ := finiteGeometricCarrier_refine_stars_pos K U hop hc
  exact ⟨r,hr⟩

/-- Star containment for relatively open charts on an open part of a target.
Only the finite geometric carrier needs to map to that open part. -/
theorem finiteGeometricCarrier_refine_relative_stars {J : Type*} (K : FiniteGeometricComplex E)
    (S : Set E) (hS : IsOpen S) (hKS : finiteGeometricCarrier K ⊆ S)
    (U : J → Set S) (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s,
      discreteVertexStar (K.iterate r).complex (K.iterate r).point v ⊆ Subtype.val '' U j := by
  apply finiteGeometricCarrier_refine_stars K _ (fun j => hS.isOpenMap_subtype_val _ (hop j))
  intro x hx
  have mem : (⟨x,hKS hx⟩ : S) ∈ ⋃ j, U j := by rw [hc];trivial
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
  exact Set.mem_iUnion.mpr ⟨j,⟨⟨x,hKS hx⟩,hj,rfl⟩⟩
end AsymptoticSierksma
