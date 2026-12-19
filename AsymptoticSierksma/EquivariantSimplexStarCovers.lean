module
public import AsymptoticSierksma.SimplexStarCovers
public import AsymptoticSierksma.EquivariantStarApproximation

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]

/-- The actual equivariant centroid sequence is subordinate to any open
cover, simultaneously on all discrete stars of each simplex. -/
theorem exists_zeroFree_equivariant_refinement_simplexStars {J : Type*}
    (f : RealSimplex I → D → ℝ)
    (U : J → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀ j, IsOpen (U j)) (hcover : (⋃j,U j)=Set.univ) :
    ∃ r, ∀ s∈((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
      ∃ j, ∀ v∈s, discreteVertexStar
        ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
        (zeroFreeEquivariantVertex I C D f r) v ⊆ U j := by
  obtain ⟨ε,hε,hsmall⟩ := CompactSpace.lebesgue_number_lemma U hopen hcover
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/4) (by positivity)
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  have hKr : K.geometry = (zeroFreeGeometricComplex I C D f).iterate r :=
    EquivariantGeometricComplex.iterate_geometry _ r
  have hmesh0 : ∀ s∈K.geometry.complex,
      Metric.diam (K.geometry.point '' (s : Set K.geometry.Vertex)) < ε/4 := by
    rw [hKr]
    exact hr
  have hx : ∀ v, (x v).val.val.val = K.geometry.point v :=
    zeroFreeEquivariantVertex_coordinates I C D f r
  have hmesh : ∀ s∈K.geometry.complex,Metric.diam (x '' (s : Set K.geometry.Vertex)) ≤ ε/4 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change dist (x v).val.val.val (x w).val.val.val ≤ ε/4
    rw [hx,hx]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.geometry.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hmesh0 s hs).le
  refine ⟨r,?_⟩
  intro s hs
  have hd : Metric.diam (simplexVertexStar K.geometry.complex x s)≤ε := by
    convert simplexVertexStar_diam_le K.geometry.complex x (ε/4) (by positivity) hmesh s hs using 1
    ring
  obtain ⟨j,hj⟩ := hsmall _ (simplexVertexStar_nonempty K.geometry.complex x s hs) hd
  exact ⟨j,fun v hv z hz => hj (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hz⟩⟩)⟩

end AsymptoticSierksma
