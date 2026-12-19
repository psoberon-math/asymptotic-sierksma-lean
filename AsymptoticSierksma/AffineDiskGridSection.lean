module
public import AsymptoticSierksma.AffineDiskGridSupportGeometry
public import AsymptoticSierksma.AffineDiskGridShell
public import AsymptoticSierksma.AffineDiskGridFine
public import AsymptoticSierksma.AffineDiskSelectedSupport
@[expose] public section
noncomputable section
open scoped BigOperators Classical InnerProductSpace
namespace AsymptoticSierksma

/-- The actual original output label, defined on every product-grid vertex. -/
def affineGridOutputPosition {L m q : ℕ} {C : Type*}
    (v : affineGridCubeSlots L (Fin (m+1)×C) q) : Fin (m+q+1) :=
  ⟨(gridCubeBase L q v).1.val+gridRank (gridCubeCoordinates L q v),by
    have h := gridRank_le (gridCubeCoordinates L q v)
    have hi := (gridCubeBase L q v).1.isLt
    omega⟩

/-- A literal endpoint in at least one coordinate of the inner cube. -/
def GridBoundaryVertex {L q : ℕ} (v : Fin q→Fin (L+1)) : Prop :=
  ∃i,(v i).val=0 ∨ (v i).val=L

/-- The actual fixed unit direction attached to a clamped grid vertex. -/
def affineGridVertexDirection {L q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (v : Fin q→Fin (L+5)) : affineEuclideanFixedSpace (ZMod p) F (Option D) :=
  embeddedGridDirection e (gridPoint (gridEvenClamp v))

/-- Interior vertices use the moving orbit; a genuine inner-boundary vertex
uses its actual nonpositive-score direction. -/
def affineGridVertexState {L q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (v : Fin q→Fin (L+5)) : Option (affineEuclideanFixedSpace (ZMod p) F (Option D)) :=
  if GridBoundaryVertex (gridEvenClamp v) then some (affineGridVertexDirection e v) else none

/-- The concrete extended-grid section. On the inner grid it is the selected
Sarkaria vertex at the actual output label. On the shell it is the inward
fixed unit direction. Both choices are made once on the global vertex set. -/
def affineGridSectionVertex {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    EuclideanSpace ℝ ((ZMod p⊕F)×Option D) :=
  if GridInnerVertex (gridCubeCoordinates (L+4) q v) then
    affineSarkariaEuclideanVertex x (affineGridOutputPosition v)
      (affineDiskSelectedColor x (affineGridOutputPosition v)
        (affineGridVertexState e (gridCubeCoordinates (L+4) q v))
        ((gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v)))
  else -(affineGridVertexDirection e (gridCubeCoordinates (L+4) q v)).val

/-- The section values always belong to the genuine reduced representation. -/
theorem affineSarkariaEuclideanVertex_reduced {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D] (x : I→D→ℝ) (i : I) (c : C) :
    affineSarkariaEuclideanVertex x i c∈affineEuclideanReducedSpace C (Option D) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  intro j
  change (∑a:C,affineAugmentedVertex x i j*((if a=c then 1 else 0)-1/(Fintype.card C:ℝ)))=0
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hc]

theorem affineGridSectionVertex_reduced {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    affineGridSectionVertex x e t v∈affineEuclideanReducedSpace (ZMod p⊕F) (Option D) := by
  unfold affineGridSectionVertex
  split
  · exact affineSarkariaEuclideanVertex_reduced _ _ _
  · exact (affineEuclideanReducedSpace _ _).neg_mem (affineGridVertexDirection e _).property.1

/-- On every generated top staircase, the global output label is precisely
the tuple index, rather than a relabeling chosen separately for that simplex. -/
theorem GridPrismTuple_outputPosition {L m q p : ℕ} [NeZero p]
    (u : Fin (m+1)→ZMod p)
    {w : Fin (m+q+1)→affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w) :
    ∀j,affineGridOutputPosition (w j)=j := by
  intro j
  apply Fin.ext
  exact GridPrismTuple_position_rank hw (fun v=>v.1.val) (fun _=>rfl) j

/-- Every inner-only actual grid simplex is exactly the previously verified
score-selected original word, with its real step order and independent shifts. -/
theorem GridPrismTuple_inner_section {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ZMod p) (u : Fin (m+1)→ZMod p)
    {w : Fin (m+q+1)→affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w)
    (hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j))) :
    ∃o:AffineDiskStepOrder (m+q) m,∀j,
      affineGridSectionVertex x e t (w j)=affineSarkariaEuclideanVertex x j
        (affineDiskSelectedColor x j
          (affineGridVertexState e (gridCubeCoordinates (L+4) q (w j)))
          (u (affineDiskInputPosition o j)+t j)) := by
  obtain ⟨o,ho⟩ := GridPrismTuple_stepOrder hw
  refine ⟨o,?_⟩
  intro j
  simp only [affineGridSectionVertex,hin j,ite_true,GridPrismTuple_outputPosition u hw j,ho j]

/-- The actual affine extension of the global grid section has no zero on
any inner-only staircase over a bad input word, including its whole boundary. -/
theorem affineGridSection_inner_ne_zero_of_bad {L m q p r d : ℕ}
    [NeZero p] [NeZero r] {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→D→ℝ)
    (hbounded : ∀part,SuccessfulColoring (Fin (m+q+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (labels : (ZMod p⊕F)≃Fin r)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ZMod p) (u : Fin (m+1)→ZMod p)
    {w : Fin (m+q+1)→affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q}
    (hw : GridPrismTuple (L+4) (fun i=>(i,u i)) q w)
    (hin : ∀j,GridInnerVertex (gridCubeCoordinates (L+4) q (w j)))
    (hbad : ¬AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u)
    (weight : RealSimplex (Fin (m+q+1))) :
    (∑j,weight.val j • affineGridSectionVertex x e t (w j))≠0 := by
  obtain ⟨o,ho⟩ := GridPrismTuple_inner_section x e t u hw hin
  simp_rw [ho]
  exact affineDiskSelectedSection_ne_zero_of_bad x hbounded labels _ u o t hbad weight

end AsymptoticSierksma
