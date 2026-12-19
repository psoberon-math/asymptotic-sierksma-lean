module
public import AsymptoticSierksma.AffineDiskChartStars
public import AsymptoticSierksma.AffineDiskFixedLabels
public import AsymptoticSierksma.OddCharacterChartSelectors
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F] [Fintype J]
variable {C V : Type*} [AddCommGroup C] [MulAction (Multiplicative C) V] [DecidableEq V]

/-- Whole target stars transport under the actual partial action, using the
given additive source action on the moving colors. -/
theorem affineMovingTargetStar_transport
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:Multiplicative C) s,s∈K→g • s∈K)
    (σ : C→+(Fin k→ZMod (2*a+1)))
    (A : V→AffinePartialTarget (2*a+1) k F J)
    (hA : ∀(g:Multiplicative C) v,A (g • v)=
      affinePartialTranslate (2*a+1) k F J (σ g.toAdd) (A v))
    (j : J×CharacterIndex (2*a+1) k a) (g : Multiplicative C) (v : V) (c : ZMod (2*a+1))
    (hc : discreteVertexStar K A v⊆affineMovingPolygonOpen a k F J j c) :
    discreteVertexStar K A (g • v)⊆affineMovingPolygonOpen a k F J j
      (c+affineMovingCharacter a k J j (σ g.toAdd)) := by
  rintro z ⟨s,hs,hv,w,hw,rfl⟩
  have hv' : v∈g⁻¹ • s := by simpa using Finset.smul_mem_smul_finset (a:=g⁻¹) hv
  have hw' : g⁻¹ • w∈g⁻¹ • s := Finset.smul_mem_smul_finset hw
  have hz := hc ⟨g⁻¹ • s,hK g⁻¹ s hs,hv',g⁻¹ • w,hw',rfl⟩
  have ht := affineMovingPolygonOpen_translate a k F J j c (σ g.toAdd) (A (g⁻¹ • w)) hz
  have he := hA g (g⁻¹ • w)
  rw [smul_inv_smul] at he
  rwa [←he] at ht

/-- Genuine source freeness and the actual target stars construct total
equivariant polygon selectors. Their local simplicial property follows from
the checked common-star polygon nerve. -/
theorem exists_affine_stage_chart_selectors
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:Multiplicative C) s,s∈K→g • s∈K)
    (hfree : ∀(g:Multiplicative C) (v:V),g • v=v→g=1)
    (σ : C→+(Fin k→ZMod (2*a+1)))
    (A : V→AffinePartialTarget (2*a+1) k F J)
    (hA : ∀(g:Multiplicative C) v,A (g • v)=
      affinePartialTranslate (2*a+1) k F J (σ g.toAdd) (A v)) :
    ∃sel : (J×CharacterIndex (2*a+1) k a)→V→ZMod (2*a+1),
      (∀j (g:Multiplicative C) s,
        s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j→
        g • s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j) ∧
      (∀j (g:Multiplicative C) v,sel j (g • v)=
        sel j v+affineMovingCharacter a k J j (σ g.toAdd)) ∧
      ∀j s,s∈coverSubcomplex K (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) j→
        s.image (sel j)∈polygonComplex (2*a+1) := by
  let actions := fun j=>characterTranslationAction ((affineMovingCharacter a k J j).comp σ)
  have htransport := affineMovingTargetStar_transport a k F J K hK σ A hA
  obtain ⟨sel,_,heq,hsimp⟩ := exists_equivariant_chart_simplicial_maps actions
    (discreteVertexStar K A) (affineMovingPolygonOpen a k F J) htransport hfree K
    (fun _=>polygonComplex (2*a+1)) (discreteVertexStars_common K A)
    (affineMovingPolygonOpen_common_face a k F J)
  refine ⟨sel,?_,heq,hsimp⟩
  intro j g s hs
  have h := coverSubcomplex_stable_actions actions (discreteVertexStar K A)
    (affineMovingPolygonOpen a k F J) htransport K
    (fun g s hs=>by simpa only [Finset.smul_finset_def] using hK g s hs) j g s hs
  simpa only [Finset.smul_finset_def] using h

/-- The fixed branch of the simultaneous target-star cover belongs to the
concrete fixed-chart complex of the actual coordinate-sign labels. -/
theorem affine_stage_fixed_cover (K : PreAbstractSimplicialComplex V)
    (A : V→AffinePartialTarget (2*a+1) k F J) (q : ℕ) (index : Fin (q+1)≃J×F)
    (s : Finset V) (hs : s∈K) (j : J×F) (b : Bool)
    (hstar : ∀v∈s,discreteVertexStar K A v⊆affineFixedSignOpen a k F J j b) :
    s∈affineFixedChartComplex a k F J q index
      (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)) := by
  obtain ⟨w,hw⟩ := (K.isRelLowerSet_faces hs).1
  have hvalue (v : V) (hv : v∈s) : A v∈affineFixedSignOpen a k F J j b :=
    hstar v hv ⟨s,hs,hv,v,hv,rfl⟩
  refine ⟨(K.isRelLowerSet_faces hs).1,index.symm j,A w,?_⟩
  intro v hv
  dsimp only
  rw [index.apply_symm_apply,
    affineFixedTargetLabel_of_mem a k F J j (A v) b (hvalue v hv)]
  exact hvalue w hw

end AsymptoticSierksma
