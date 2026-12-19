module
public import AsymptoticSierksma.AffineDiskRefinedCover
public import AsymptoticSierksma.AffineDiskCharacterTransport
public import AsymptoticSierksma.CoverSubcomplexSelectors
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The target images on a refined vertex star use only original carrier points. -/
def finiteCarrierStarImage {T : Type*} (K : FiniteGeometricComplex E) (r : ℕ)
    (A : finiteGeometricCarrier K → T) (v : (K.iterate r).Vertex) : Set T :=
  A '' (Subtype.val ⁻¹' discreteVertexStar (K.iterate r).complex (K.iterate r).point v)

theorem finiteCarrierStarImage_common {T : Type*} (K : FiniteGeometricComplex E) (r : ℕ)
    (A : finiteGeometricCarrier K → T) (s : Finset (K.iterate r).Vertex)
    (hs : s∈(K.iterate r).complex) : ∃ x, ∀ v∈s, x∈finiteCarrierStarImage K r A v := by
  obtain ⟨w,hw⟩ := ((K.iterate r).complex.isRelLowerSet_faces hs).1
  obtain ⟨t,ht,hsub⟩ := iterate_closedFace_carrier K r s hs
  let x : finiteGeometricCarrier K := ⟨(K.iterate r).point w,Set.mem_iUnion.mpr
    ⟨⟨t,ht⟩,hsub (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hw))⟩⟩
  exact ⟨A x,fun v hv => ⟨x,⟨s,hs,hv,w,hw,rfl⟩,rfl⟩⟩

theorem finiteCarrierStarImage_refine_pos {T J : Type*} [TopologicalSpace T] (K : FiniteGeometricComplex E)
    (A : finiteGeometricCarrier K → T) (hA : Continuous A) (U : J → Set T)
    (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ U j := by
  classical
  have hrel (j : J) : ∃ W : Set E, IsOpen W ∧ Subtype.val ⁻¹' W = A ⁻¹' U j :=
    isOpen_induced_iff.mp ((hop j).preimage hA)
  choose W hW heq using hrel
  have hcov : finiteGeometricCarrier K ⊆ ⋃ j, W j := by
    intro x hx
    have h : A ⟨x,hx⟩ ∈ ⋃ j, U j := by rw [hc];trivial
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨j,show (⟨x,hx⟩ : finiteGeometricCarrier K)∈Subtype.val ⁻¹' W j from (heq j).symm ▸ hj⟩
  obtain ⟨r,hpos,hr⟩ := finiteGeometricCarrier_refine_stars_pos K W hW hcov
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := hr s hs
  refine ⟨j,?_⟩
  rintro v hv _ ⟨x,hx,rfl⟩
  exact show x∈A ⁻¹' U j from heq j ▸ (show x∈Subtype.val ⁻¹' W j from hj v hv hx)

theorem finiteCarrierStarImage_refine {T J : Type*} [TopologicalSpace T] (K : FiniteGeometricComplex E)
    (A : finiteGeometricCarrier K → T) (hA : Continuous A) (U : J → Set T)
    (hop : ∀ j, IsOpen (U j)) (hc : (⋃ j, U j) = Set.univ) :
    ∃ r, ∀ s∈(K.iterate r).complex, ∃ j, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ U j := by
  obtain ⟨r,_,hr⟩ := finiteCarrierStarImage_refine_pos K A hA U hop hc
  exact ⟨r,hr⟩

/-- The finite sign and Fourier charts simultaneously cover actual subcomplexes
of one genuine finite refinement of the disk carrier. -/
theorem affineDisk_refined_chart_cover_pos (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]
    (K : FiniteGeometricComplex E) (A : finiteGeometricCarrier K → AffinePartialTarget (2*a+1) k F J)
    (hA : Continuous A) :
    ∃ r, 0<r ∧ ∀ s∈(K.iterate r).complex,
      (∃ j, s∈coverSubcomplex (K.iterate r).complex (finiteCarrierStarImage K r A)
        (affineMovingPolygonOpen a k F J) j) ∨
      (∃ j, ∃ b, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ affineFixedSignOpen a k F J j b) := by
  obtain ⟨r,hpos,hr⟩ := finiteCarrierStarImage_refine_pos K A hA (affinePartialChart a k F J)
    (isOpen_affinePartialChart a k F J) (affinePartialCharts_cover a k F J)
  refine ⟨r,hpos,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := hr s hs
  rcases j with ⟨j,c⟩ | ⟨j,b⟩
  · exact Or.inl ⟨j,hs,fun v hv => ⟨c,hj v hv⟩⟩
  · exact Or.inr ⟨j,b,hj⟩

/-- The finite sign and Fourier charts simultaneously cover actual subcomplexes
of one genuine finite refinement of the disk carrier. -/
theorem affineDisk_refined_chart_cover (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]
    (K : FiniteGeometricComplex E) (A : finiteGeometricCarrier K → AffinePartialTarget (2*a+1) k F J)
    (hA : Continuous A) :
    ∃ r, ∀ s∈(K.iterate r).complex,
      (∃ j, s∈coverSubcomplex (K.iterate r).complex (finiteCarrierStarImage K r A)
        (affineMovingPolygonOpen a k F J) j) ∨
      (∃ j, ∃ b, ∀ v∈s, finiteCarrierStarImage K r A v ⊆ affineFixedSignOpen a k F J j b) := by
  obtain ⟨r,_,hr⟩ := affineDisk_refined_chart_cover_pos a k F J K A hA
  exact ⟨r,hr⟩
end AsymptoticSierksma
