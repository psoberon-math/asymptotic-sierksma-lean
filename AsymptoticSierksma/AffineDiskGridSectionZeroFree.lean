module
public import AsymptoticSierksma.AffineDiskGridSection
public import AsymptoticSierksma.AffineDiskGridShellFine
public import AsymptoticSierksma.AffineDiskShellHull
public import AsymptoticSierksma.AffineDiskHullMinimum
public import AsymptoticSierksma.AffineDiskGridBadComplex

/-! Zero-freeness of the actual globally defined grid section on whole
closed mixed shell simplices, uniformly in every independent color shift. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

theorem affineGridSection_shell_hull_zero_notMem {L m q p : ℕ} [NeZero p]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1) → ZMod p) (u : Fin (m+1) → ZMod p)
    (w : Fin (m+q+1) → affineGridCubeSlots (L+4) (Fin (m+1) × ZMod p) q)
    (hw : GridPrismTuple (L+4) (fun i => (i,u i)) q w)
    (hout : ∃ j, ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j)))
    (δ ε : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : affineSarkariaVertexBound (C:=ZMod p ⊕ F) x * ε < δ*(1-ε))
    (hmin : ∀ z ∈ affineProperSkeleton (Fin (m+q+1)) (ZMod p ⊕ F),
      δ ≤ ‖affineSarkariaEuclideanMap x z‖)
    (y : affineEuclideanFixedSpace (ZMod p) F (Option D)) (hy : ‖y‖ = 1)
    (hunit : ∀ j, ‖affineGridVertexDirection e (gridCubeCoordinates (L+4) q (w j))‖ = 1)
    (hnear : ∀ j, dist y (affineGridVertexDirection e (gridCubeCoordinates (L+4) q (w j))) ≤ ε) :
    (0 : EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉
      convexHull ℝ (Set.range (fun j => affineGridSectionVertex x e t (w j))) := by
  let v := fun j => gridCubeCoordinates (L+4) q (w j)
  let s := Finset.univ.image v
  have hvs (j) : v j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hcell : ∃ a : Fin q → Fin (L+4), ∀ z ∈ s, ∀ i,
      (a i).val ≤ (z i).val ∧ (z i).val ≤ (a i).val+1 := by
    obtain ⟨a,ha⟩ := GridPrismTuple_cell_bounds hw
    refine ⟨a,?_⟩
    intro z hz i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha j i
  have hsout : ∃ z ∈ s, ¬ GridInnerVertex z := by
    obtain ⟨j,hj⟩ := hout
    exact ⟨v j,hvs j,hj⟩
  have hboundary := gridEvenClamp_shell_boundary_of_bounds s hcell hsout
  have hstate (j) : affineGridVertexState e (v j) = some (affineGridVertexDirection e (v j)) := by
    have hb : GridBoundaryVertex (gridEvenClamp (v j)) := by
      obtain ⟨i,hi⟩ := hboundary
      refine ⟨i,?_⟩
      rcases hi with hi | hi
      · exact Or.inl (hi _ (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩))
      · exact Or.inr (hi _ (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩))
    simp only [affineGridVertexState,hb,ite_true]
  let P := fun j => GridInnerVertex (v j)
  let A := fun j => affineGridSectionVertex x e t (w j)
  let S := Set.range (fun j : {j // P j} => A j.val)
  let T := Set.range (fun j : {j // ¬ P j} => A j.val)
  have hsplit : Set.range A = S ∪ T := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : P j
      · exact Or.inl ⟨⟨j,hj⟩,rfl⟩
      · exact Or.inr ⟨⟨j,hj⟩,rfl⟩
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> exact ⟨j.val,rfl⟩
  change (0:EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉ convexHull ℝ (Set.range A)
  rw [hsplit]
  apply affineDisk_shell_convexHull_zero_notMem S T y.val δ
    (affineSarkariaVertexBound (C:=ZMod p ⊕ F) x) ε hδ hε hmesh
  · intro z hz
    let pos : {j // P j} ↪ Fin (m+q+1) := ⟨Subtype.val,Subtype.val_injective⟩
    let color : {j // P j} → ZMod p ⊕ F := fun j =>
      affineDiskSelectedColor x j.val (affineGridVertexState e (v j.val))
        ((gridCubeBase (L+4) q (w j.val)).2+t j.val)
    obtain ⟨i₀,hi₀⟩ := gridShell_inner_output_missing_of_bounds m s hcell hsout
    have hmiss : i₀ ∉ Set.range pos := by
      rintro ⟨j,hj⟩
      have hh := hi₀ (gridCubeBase (L+4) q (w j.val)).1 (v j.val) (hvs _) j.property
      have hp := GridPrismTuple_position_rank hw (fun z => z.1.val) (fun _ => rfl) j.val
      exact hh (hp.trans (congrArg Fin.val hj))
    have heq : S = Set.range (fun j => affineSarkariaEuclideanVertex x (pos j) (color j)) := by
      change Set.range (fun j : {j // P j} => A j.val) = _
      apply congrArg Set.range
      funext j
      have hj : GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
      simp only [A,affineGridSectionVertex,hj,ite_true,GridPrismTuple_outputPosition u hw]
      rfl
    exact affineSarkaria_hull_minimum_of_missing x δ hmin pos color i₀ hmiss z (heq ▸ hz)
  · rintro _ ⟨j,rfl⟩
    have hj : GridInnerVertex (v j.val) := j.property
    have heq : A j.val = affineSarkariaEuclideanVertex x j.val
        (affineDiskBoundaryColor x j.val (affineGridVertexDirection e (v j.val))
          ((gridCubeBase (L+4) q (w j.val)).2+t j.val)) := by
      simp only [A,affineGridSectionVertex,hj,ite_true,GridPrismTuple_outputPosition u hw,
        hstate,affineDiskSelectedColor_boundary,v]
    change ⟪A j.val,y.val⟫_ℝ ≤ _
    rw [heq]
    apply affineDisk_boundary_vertex_estimate _ (affineGridVertexDirection e (v j.val)).val y.val
      (affineSarkariaVertexBound (C:=ZMod p ⊕ F) x) ε
      (affineSarkariaVertex_le_bound x _ _)
    · exact hnear j.val
    · exact affineDiskBoundaryColor_nonpos x _ _ _
  · rintro _ ⟨j,rfl⟩
    have hj : ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
    change ‖affineGridSectionVertex x e t (w j.val)‖ ≤ 1
    simp only [affineGridSectionVertex,hj,ite_false,norm_neg]
    exact le_of_eq (hunit j.val)
  · rintro _ ⟨j,rfl⟩
    have hj : ¬ GridInnerVertex (gridCubeCoordinates (L+4) q (w j.val)) := j.property
    change ⟪affineGridSectionVertex x e t (w j.val),y.val⟫_ℝ ≤ -(1-ε)
    simp only [affineGridSectionVertex,hj,ite_false,inner_neg_left]
    have hn := hnear j.val
    change dist y.val (affineGridVertexDirection e (v j.val)).val ≤ ε at hn
    have hh := affineDisk_near_unit_inner_lower (affineGridVertexDirection e (v j.val)).val y.val ε hy
      (by simpa only [dist_eq_norm,norm_sub_rev] using hn)
    exact neg_le_neg hh

/-- A single sufficiently fine even-offset grid works for every shift and
all actual shell staircases. The constants are obtained from the genuine
proper-skeleton minimum, rather than supplied as independent hypotheses. -/
theorem exists_affineGridSection_shell_zeroFree {m q p : ℕ} [NeZero p]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (hzero : ∀z : DeletedJoin (Fin (m+q+1)) (ZMod p ⊕ F),
      (∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap (Fin (m+q+1)) (ZMod p ⊕ F) D (affineSimplexMap x) z≠0)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D)) :
    ∃N:ℕ,0<N ∧ ∀L:ℕ,N≤L → ∀t : Fin (m+q+1) → ZMod p,
      ∀u : Fin (m+1) → ZMod p,
      ∀w : Fin (m+q+1) → affineGridCubeSlots (L+4) (Fin (m+1) × ZMod p) q,
      GridPrismTuple (L+4) (fun i => (i,u i)) q w →
      (∃j,¬GridInnerVertex (gridCubeCoordinates (L+4) q (w j))) →
      (0 : EuclideanSpace ℝ ((ZMod p ⊕ F) × Option D)) ∉
        convexHull ℝ (Set.range (fun j => affineGridSectionVertex x e t (w j))) := by
  obtain ⟨δ,hδ,hmin⟩ := exists_affineSarkaria_skeleton_minimum x hzero
  let M := affineSarkariaVertexBound (C:=ZMod p ⊕ F) x
  have hM : 0<M := affineSarkariaVertexBound_pos x
  let ε := δ/(2*(M+δ))
  have hε : 0<ε := by dsimp [ε]; positivity
  have he : (M+δ)*ε=δ/2 := by dsimp [ε]; field_simp
  have hε1 : ε<1 := by nlinarith
  have hmesh : M*ε<δ*(1-ε) := by nlinarith
  obtain ⟨N,hN,hclose⟩ := exists_grid_shell_radial_threshold_of_bounds e ε hε
  refine ⟨N,hN,?_⟩
  intro L hNL t u w hw hout
  let v := fun j => gridCubeCoordinates (L+4) q (w j)
  let s := Finset.univ.image v
  have hvs (j) : v j∈s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hcell : ∃a:Fin q→Fin (L+4),∀z∈s,∀i,
      (a i).val≤(z i).val ∧ (z i).val≤(a i).val+1 := by
    obtain ⟨a,ha⟩ := GridPrismTuple_cell_bounds hw
    refine ⟨a,?_⟩
    intro z hz i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ha j i
  have hsout : ∃z∈s,¬GridInnerVertex z := by
    obtain ⟨j,hj⟩ := hout
    exact ⟨v j,hvs j,hj⟩
  have hboundary := gridEvenClamp_shell_boundary_of_bounds s hcell hsout
  have hvh (j) : gridPoint (gridEvenClamp (v j)) ∈
      convexHull ℝ (gridPoint '' (↑(s.image gridEvenClamp) : Set (Fin q→Fin (L+1)))) :=
    subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
      (Finset.mem_image.mpr ⟨v j,hvs j,rfl⟩ : gridEvenClamp (v j)∈s.image gridEvenClamp))
  have hunit (j) : ‖affineGridVertexDirection e (v j)‖=1 :=
    embeddedGridDirection_unit e (hN.trans_le hNL) (s.image gridEvenClamp) hboundary _ (hvh j)
  apply affineGridSection_shell_hull_zero_notMem x e t u w hw hout δ ε hδ hε1 hmesh hmin
    (affineGridVertexDirection e (v 0)) (hunit 0) hunit
  intro j
  exact (hclose L hNL s hcell hsout _ (hvh 0) _ (hvs j)).le

/-- Every actual bad product cell has a zero-free closed hull for a single
uniform grid, simultaneously for all independent color shifts. This includes
inner cells, mixed collar cells, all-outer cells, and their subfaces. -/
theorem exists_affineGridSection_zeroFree {m q p r d : ℕ} [NeZero p] [NeZero r]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1) → D → ℝ)
    (hbounded : ∀part,SuccessfulColoring (Fin (m+q+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (hzero : ∀z : DeletedJoin (Fin (m+q+1)) (ZMod p ⊕ F),
      (∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap (Fin (m+q+1)) (ZMod p ⊕ F) D (affineSimplexMap x) z≠0)
    (labels : (ZMod p⊕F)≃Fin r)
    (e : (Fin q → ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D)) :
    ∃N:ℕ,0<N ∧ ∀L:ℕ,N≤L → ∀t : Fin (m+q+1) → ZMod p,
      ∀s∈affineGridBadComplex (r:=r) (d:=d) (affineSimplexMap x) t m (L+4) q,
      (0 : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))∉
        convexHull ℝ (affineGridSectionVertex (L:=L) x e t '' (s : Set _)) := by
  obtain ⟨N,hN,hNzero⟩ := exists_affineGridSection_shell_zeroFree x hzero e
  refine ⟨N,hN,?_⟩
  intro L hNL t s hs hz
  obtain ⟨u,hu,w,hw,θ,hθ⟩ := affineGridBadComplex_carrier_cases (affineSimplexMap x) t
    m (L+4) q (affineGridSectionVertex x e t) s hs 0 hz
  by_cases hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j))
  · exact affineGridSection_inner_ne_zero_of_bad x hbounded labels e t u hw hin hu θ hθ
  · apply hNzero L hNL t u w hw (not_forall.mp hin)
    rw [←Set.image_univ]
    exact (affine_face_hull_iff _ _ _).mpr ⟨θ,by simp, hθ⟩

end AsymptoticSierksma
