module
public import AsymptoticSierksma.AffineDiskChartSelectors
public import AsymptoticSierksma.AffineDiskRefinedVertices
public import AsymptoticSierksma.AffineDiskPositiveRefinement
public import AsymptoticSierksma.AffineDiskTargetAction
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F] [Fintype J]
local instance : DistribMulAction (Multiplicative (ZMod (2*a+1)))
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetAction (ZMod (2*a+1)) F J
local instance : SMulCommClass (Multiplicative (ZMod (2*a+1))) ℝ
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetComm (ZMod (2*a+1)) F J

variable (K : EquivariantGeometricComplex (Multiplicative (ZMod (2*a+1)))
  (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)))
  (hred : ∀x∈finiteGeometricCarrier K.geometry,
    x∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J)
  (hzero : ∀x∈finiteGeometricCarrier K.geometry,x≠0)

/-- The actual target map on the entire original zero-free geometric carrier. -/
def affineDiskCarrierTarget : finiteGeometricCarrier K.geometry→AffinePartialTarget (2*a+1) 1 F J :=
  fun x=>affineDiskNonzeroTarget F J (2*a+1) x.val (hred x.val x.property) (hzero x.val x.property)

theorem affineDiskCarrierTarget_continuous : Continuous (affineDiskCarrierTarget a F J K hred hzero) :=
  affineDiskNonzeroTarget_continuous F J (2*a+1) Subtype.val continuous_subtype_val
    (fun x=>hred x.val x.property) (fun x=>hzero x.val x.property)

/-- Literal centroid coordinates of a positive refinement stage, with no
choice of a representative target point and no value at an unused vertex. -/
def affineDiskCentroidTarget (r : ℕ) :
    (K.iterate (r+1)).geometry.Vertex→AffinePartialTarget (2*a+1) 1 F J :=
  fun v=>affineDiskNonzeroTarget F J (2*a+1) ((K.iterate (r+1)).geometry.point v)
    (hred _ (equivariant_iterate_vertex_mem_carrier K r v))
    (hzero _ (equivariant_iterate_vertex_mem_carrier K r v))

@[simp] theorem affineDiskCentroidTarget_entry (r : ℕ)
    (v : (K.iterate (r+1)).geometry.Vertex) (c : AffinePartialColors (2*a+1) 1 F) (j : J) :
    (affineDiskCentroidTarget a F J K hred hzero r v).val c j=
      (K.iterate (r+1)).geometry.point v (affineDiskOneAxis F (2*a+1) c,j) := rfl

theorem affineDiskCentroidTarget_equivariant (r : ℕ)
    (g : Multiplicative (ZMod (2*a+1))) (v : (K.iterate (r+1)).geometry.Vertex) :
    affineDiskCentroidTarget a F J K hred hzero r (g • v)=
      affinePartialTranslate (2*a+1) 1 F J (fun _=>g.toAdd)
        (affineDiskCentroidTarget a F J K hred hzero r v) := by
  apply Subtype.ext
  funext c j
  rw [affineDiskCentroidTarget_entry,(K.iterate (r+1)).point_smul]
  cases c with
  | inr f => rfl
  | inl c =>
    change (K.iterate (r+1)).geometry.point v (.inl (c default + -g.toAdd),j)=
      (K.iterate (r+1)).geometry.point v (.inl (c default-g.toAdd),j)
    rw [sub_eq_add_neg]

/-- Images of the original carrier stars are exactly the ordinary discrete
stars of the actual centroid target map. -/
theorem affineDiskCentroidTarget_star (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex) :
    affineDiskCarrierTarget a F J K hred hzero ''
        (Subtype.val ⁻¹' discreteVertexStar (K.iterate (r+1)).geometry.complex
          (K.iterate (r+1)).geometry.point v)=
      discreteVertexStar (K.iterate (r+1)).geometry.complex
        (affineDiskCentroidTarget a F J K hred hzero r) v := by
  ext z
  constructor
  · rintro ⟨x,⟨s,hs,hv,w,hw,hx⟩,rfl⟩
    refine ⟨s,hs,hv,w,hw,?_⟩
    apply Subtype.ext
    funext c j
    change x.val (affineDiskOneAxis F (2*a+1) c,j)=_
    rw [hx]
    rfl
  · rintro ⟨s,hs,hv,w,hw,rfl⟩
    refine ⟨⟨(K.iterate (r+1)).geometry.point w,
      equivariant_iterate_vertex_mem_carrier K r w⟩,⟨s,hs,hv,w,hw,rfl⟩,rfl⟩

def affineDiskMovingStageComplex (r : ℕ) (j : J×CharacterIndex (2*a+1) 1 a) :=
  coverSubcomplex (K.iterate (r+1)).geometry.complex
    (discreteVertexStar (K.iterate (r+1)).geometry.complex
      (affineDiskCentroidTarget a F J K hred hzero r)) (affineMovingPolygonOpen a 1 F J) j

/-- Actual centroid refinement, actual partial target values, and genuine
free source faces supply all the chart data required by the mixed relative
primitive. The only geometric hypotheses are reduction and nonvanishing on
the original closed carrier. -/
theorem exists_affine_refined_chart_selectors
    (hfree : ∀(g:Multiplicative (ZMod (2*a+1))) s,s∈K.geometry.complex→g • s=s→g=1)
    (q : ℕ) (index : Fin (q+1)≃J×F) :
    ∃r,∃sel : (J×CharacterIndex (2*a+1) 1 a)→(K.iterate (r+1)).geometry.Vertex→ZMod (2*a+1),
      (∀j (g:Multiplicative (ZMod (2*a+1))) s,
        s∈affineDiskMovingStageComplex a F J K hred hzero r j→
        g • s∈affineDiskMovingStageComplex a F J K hred hzero r j) ∧
      (∀j (g:Multiplicative (ZMod (2*a+1))) s,
        s∈affineDiskMovingStageComplex a F J K hred hzero r j→g • s=s→g=1) ∧
      (∀j (g:Multiplicative (ZMod (2*a+1))) v,sel j (g • v)=sel j v+
        affineMovingCharacter a 1 J j (fun _=>g.toAdd)) ∧
      (∀j s,s∈affineDiskMovingStageComplex a F J K hred hzero r j→
        s.image (sel j)∈polygonComplex (2*a+1)) ∧
      ∀s∈(K.iterate (r+1)).geometry.complex,
        (∃j,s∈affineDiskMovingStageComplex a F J K hred hzero r j) ∨
        s∈affineFixedChartComplex a 1 F J q index
          (fun i v=>affineFixedTargetLabel a 1 F J (index i)
            (affineDiskCentroidTarget a F J K hred hzero r v)) := by
  classical
  obtain ⟨r,hpos,hr⟩ := affineDisk_refined_chart_cover_pos a 1 F J K.geometry
    (affineDiskCarrierTarget a F J K hred hzero)
    (affineDiskCarrierTarget_continuous a F J K hred hzero)
  cases r with
  | zero => omega
  | succ r =>
    unfold finiteCarrierStarImage at hr
    rw [←K.iterate_geometry (r+1)] at hr
    simp_rw [affineDiskCentroidTarget_star] at hr
    let σ : ZMod (2*a+1)→+(Fin 1→ZMod (2*a+1)) :=
      { toFun := fun t _=>t
        map_zero' := rfl
        map_add' := fun _ _=>rfl }
    obtain ⟨sel,hstable,hequiv,hsimp⟩ := exists_affine_stage_chart_selectors a 1 F J
      (K.iterate (r+1)).geometry.complex (K.iterate (r+1)).face_stable
      (equivariant_iterate_vertex_free K hfree r) σ
      (affineDiskCentroidTarget a F J K hred hzero r)
      (affineDiskCentroidTarget_equivariant a F J K hred hzero r)
    refine ⟨r,sel,hstable,?_,hequiv,hsimp,?_⟩
    · intro j g s hs hgs
      exact K.iterate_face_free hfree (r+1) g s hs.1 hgs
    · intro s hs
      rcases hr s hs with hmove | ⟨j,b,hfixed⟩
      · exact Or.inl hmove
      · exact Or.inr (affine_stage_fixed_cover a 1 F J (K.iterate (r+1)).geometry.complex
          (affineDiskCentroidTarget a F J K hred hzero r) q index s hs j b hfixed)

end AsymptoticSierksma
