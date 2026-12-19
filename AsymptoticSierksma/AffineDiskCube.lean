module
public import AsymptoticSierksma.AffineDiskRefinement
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Boolean-cube boundary simplices are inclusion chains of corners contained
in one actual coordinate side. The zero-dimensional cube has empty boundary. -/
def cubeBoundaryComplex (q : ℕ) : PreAbstractSimplicialComplex (Finset (Fin q)) where
  faces := {t | t.Nonempty ∧
    (∀u∈t,∀v∈t,u⊆v ∨ v⊆u) ∧
    ((∃i:Fin q,∀v∈t,i∈v) ∨ (∃i:Fin q,∀v∈t,i∉v))}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1,?_⟩
    intro s hst hs
    refine ⟨hs,fun u hu v hv => ht.2.1 u (hst hu) v (hst hv),?_⟩
    rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,fun v hv=>hi v (hst hv)⟩
    · exact Or.inr ⟨i,fun v hv=>hi v (hst hv)⟩

/-- The centered cube corners are literal vectors with coordinates ±1. -/
def cubeCorner (q : ℕ) (s : Finset (Fin q)) (i : Fin q) : ℝ :=
  if i∈s then 1 else -1

theorem cubeBoundary_rank_injOn (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) : Set.InjOn Finset.card (t : Set (Finset (Fin q))) := by
  intro u hu v hv h
  rcases ht.2.1 u hu v hv with huv | hvu
  · exact Finset.eq_of_subset_of_card_le huv h.ge
  · exact (Finset.eq_of_subset_of_card_le hvu h.le).symm

/-- The boundary triangulation has the correct dimension q−1. -/
theorem cubeBoundary_card_le (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) : t.card≤q := by
  classical
  have hinj := cubeBoundary_rank_injOn q t ht
  rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hsub : t.image Finset.card⊆Finset.Icc 1 q := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨i,hi v hv⟩,by simpa using Finset.card_le_univ v⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h
    simpa using h
  · have hsub : t.image Finset.card⊆Finset.range q := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      apply Finset.mem_range.mpr
      have hlt : v.card<(Finset.univ : Finset (Fin q)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,by
          intro h;exact hi v hv (h ▸ Finset.mem_univ i)⟩)
      simpa using hlt
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injOn hinj,Finset.card_range] using h

theorem cubeCorner_norm_le (q : ℕ) (s : Finset (Fin q)) : ‖cubeCorner q s‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  simp [cubeCorner]
  split <;> norm_num

/-- Every boundary closed simplex lies in one side of the centered cube. -/
theorem cubeBoundary_hull_side (q : ℕ) (t : Finset (Finset (Fin q)))
    (ht : t∈cubeBoundaryComplex q) :
    ∃i:Fin q,∃a:ℝ,(a=1 ∨ a=-1) ∧
      ∀y∈convexHull ℝ (cubeCorner q '' (t : Set (Finset (Fin q)))),y i=a := by
  classical
  have hconv (i : Fin q) (a : ℝ) : Convex ℝ {y : Fin q→ℝ | y i=a} := by
    intro u hu v hv a' b' ha hb hab
    change a' * u i + b' * v i = a
    rw [hu,hv,←add_mul,hab,one_mul]
  rcases ht.2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
  · refine ⟨i,1,Or.inl rfl,fun y hy => ?_⟩
    apply convexHull_min ?_ (hconv i 1) hy
    rintro _ ⟨v,hv,rfl⟩
    simp [cubeCorner,hi v hv]
  · refine ⟨i,-1,Or.inr rfl,fun y hy => ?_⟩
    apply convexHull_min ?_ (hconv i (-1)) hy
    rintro _ ⟨v,hv,rfl⟩
    simp [cubeCorner,hi v hv]

/-- The finite geometric boundary model with its actual coordinate positions. -/
def cubeBoundaryGeometry (q : ℕ) : FiniteGeometricComplex (Fin q→ℝ) where
  Vertex := Finset (Fin q)
  finiteVertex := inferInstance
  complex := cubeBoundaryComplex q
  point := cubeCorner q

theorem cubeBoundaryGeometry_avoids_zero (q : ℕ) :
    ∀y∈finiteGeometricCarrier (cubeBoundaryGeometry q),y≠0 := by
  intro y hy hzero
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i,a,ha,hside⟩ := cubeBoundary_hull_side q t.val t.property
  have h := hside y ht
  rw [hzero] at h
  change 0=a at h
  rcases ha with rfl | rfl <;> norm_num at h

theorem cubeBoundaryGeometry_mesh (q : ℕ) :
    ∀t∈(cubeBoundaryGeometry q).complex,
      Metric.diam ((cubeBoundaryGeometry q).point '' (t : Set _))≤2 := by
  intro t ht
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  have h := dist_le_norm_add_norm (cubeCorner q v) (cubeCorner q w)
  exact h.trans (by linarith [cubeCorner_norm_le q v,cubeCorner_norm_le q w])

/-- A concrete finite radial boundary mesh at every positive precision.
Every active vertex is close to every direction in the whole closed simplex. -/
theorem exists_cubeBoundary_radial_fine (q : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈((cubeBoundaryGeometry q).iterate r).complex,∀y∈convexHull ℝ
      (((cubeBoundaryGeometry q).iterate r).point ''
        (s : Set ((cubeBoundaryGeometry q).iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((cubeBoundaryGeometry q).iterate r).point v))<ε :=
  exists_iterate_radial_fine (cubeBoundaryGeometry q) q 2 (by norm_num)
    (fun s hs => (cubeBoundary_card_le q s hs).trans (by omega))
    (cubeBoundaryGeometry_mesh q) (cubeBoundaryGeometry_avoids_zero q) ε hε

end AsymptoticSierksma
