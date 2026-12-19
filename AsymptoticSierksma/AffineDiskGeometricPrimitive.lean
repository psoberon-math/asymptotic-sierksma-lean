module
public import AsymptoticSierksma.AffineDiskMixedDescent
public import AsymptoticSierksma.AffineDiskMixedGridReference
public import AsymptoticSierksma.AffineDiskRefinedSelectors
public import AsymptoticSierksma.AffineDiskRefinedTargetSides
public import AsymptoticSierksma.AffineDiskGridEquivariant
public import AsymptoticSierksma.AffineDiskGridCellSlant
public import AsymptoticSierksma.AffineMovingNormalize
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a:ℕ) [Fact (2*a+1).Prime] (F J:Type*) [Fintype F] [Fintype J]
local instance : DistribMulAction (Multiplicative (ZMod (2*a+1)))
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)):=affineDiskTargetAction (ZMod (2*a+1)) F J
local instance : SMulCommClass (Multiplicative (ZMod (2*a+1))) ℝ
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)):=affineDiskTargetComm (ZMod (2*a+1)) F J

local instance (L m q:ℕ) : MulAction (Multiplicative (ZMod (2*a+1)))
    (affineGridCubeSlots L (Fin (m+1)×ZMod (2*a+1)) (q+1)) :=
  affineGridCubeColorAction L (q+1) (Fin (m+1)) (ZMod (2*a+1))

/-- The full relative geometric bridge on the actual finite bad-grid complex.
Only literal reduced, nonzero section geometry and inward coordinate signs
are assumed; character primitives, subdivisions, relative descent, disk
integration, and the nonzero scalar comparison are all proved constructions. -/
theorem grid_bad_primitive_of_geometric_data {N R d:ℕ} {D:Type*}
    (ha:0<a) (n q L:ℕ) (hL:0<L)
    (f:RealSimplex (Fin (N+1))→D) (t:Fin (N+1)→ZMod (2*a+1))
    (eM:Fin (n+1)≃J×CharacterIndex (2*a+1) 1 a) (eQ:Fin (q+1)≃J×F)
    (P:affineGridCubeSlots L (Fin (2*n+2+1)×ZMod (2*a+1)) (q+1)→
      EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J))
    (hP:∀(g:Multiplicative (ZMod (2*a+1))) v,P (g • v)=g • P v)
    (hred:∀v,P v∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J)
    (hzero:∀x∈finiteGeometricCarrier
      (affineBadGridEquivariant (r:=R) (d:=d) f t (2*n+2) L (q+1) P hP).geometry,x≠0)
    (hside:∀(i:Fin (q+1)) (s:Bool) v,v∈affineGridSideSet L (q+1) (i,s) →
      if s then P v (Sum.inr (eQ i).2,(eQ i).1)<0 else 0<P v (Sum.inr (eQ i).2,(eQ i).1)) :
    ∃φ:List (Fin (2*n+2+1)×ZMod (2*a+1))→ZMod (2*a+1),
      (∀g l,φ (l.map (fun v=>(v.1,v.2+g)))=φ l) ∧
      ∀σ:OrderedJoinFace (2*n+2) (2*n+2) (ZMod (2*a+1)),
        affineDiskBadFace (r:=R) d f t (2*n+2) σ →
        listCarryCochain (2*a+1) (n+1) Prod.snd σ.vertexWord=
          evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  by_cases hbad:∃u:Fin (2*n+2+1)→ZMod (2*a+1),¬AffineDiskGoodWord (r:=R) d f t u
  · let K:=affineBadGridEquivariant (r:=R) (d:=d) f t (2*n+2) L (q+1) P hP
    have hne:Nonempty (BarycentricVertex K.geometry.complex):=
      (affineGridBadComplex_nonempty_iff (r:=R) (d:=d) f t (2*n+2) L (q+1) hL).mpr hbad
    let fallback:BarycentricVertex K.geometry.complex:=Classical.choice hne
    have hfne:=(K.geometry.complex.isRelLowerSet_faces fallback.property).1
    letI:Inhabited K.geometry.Vertex:=⟨hfne.choose⟩
    have hredK:∀x∈finiteGeometricCarrier K.geometry,
        x∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J:=by
      intro x hx
      obtain ⟨s,hs⟩:=Set.mem_iUnion.mp hx
      apply convexHull_min _ (Submodule.convex _) hs
      rintro y ⟨v,hv,rfl⟩
      exact hred v
    have hfree:=affineGridBadComplex_face_free (r:=R) (d:=d) f t (2*n+2) L (q+1)
    obtain ⟨r,sel,hC,hCf,hseleq,hsel,hcover⟩:=
      exists_affine_refined_chart_selectors a F J K hredK hzero hfree q eQ
    let label:Fin (n+1)→(Fin (2*n+2+1)×ZMod (2*a+1))→ZMod (2*a+1):=
      fun j v=>vectorLinearCharacter (2*a+1) 1 (characterVector (2*a+1) 1 a (eM j).2) (fun _=>v.2)
    let χ:Fin (n+1)→Multiplicative (ZMod (2*a+1))→ZMod (2*a+1):=
      fun j g=>affineMovingCharacter a 1 J (eM j) (fun _=>g.toAdd)
    let b:Fin (L+1)→ZMod (2*a+1):=affineGridEndpointValue L
    have hb:b (Fin.last L)-b 0=1:=affineGridEndpointValue_normalized hL
    have hz:(0:Fin (L+1))≠Fin.last L:=by
      intro he
      have hh:=congrArg Fin.val he
      simp only [Fin.val_zero,Fin.val_last] at hh
      omega
    have hlabel:∀j g v,label j (gridCubeBase L (q+1) (g • v))=
        label j (gridCubeBase L (q+1) v)+χ j g:=by
      intro j g v
      calc
        _ = label j ((gridCubeBase L (q+1) v).1,g.toAdd+(gridCubeBase L (q+1) v).2) :=
          congrArg (label j) (gridCubeBase_smul L (q+1) g v)
        _ = _ := by
          simp only [label,χ,affineMovingCharacter]
          rw [show (fun _ : Fin 1=>g.toAdd+(gridCubeBase L (q+1) v).2)=
            (fun _ : Fin 1=>g.toAdd)+(fun _ : Fin 1=>(gridCubeBase L (q+1) v).2) from rfl,map_add]
          exact add_comm _ _
    obtain ⟨Φ,hΦi,hΦ,hΦside⟩:=exists_affine_mixed_descended_primitive a 1 n q ha F J K fallback
      hfree (r+1) (fun j=>affineDiskMovingStageComplex a F J K hredK hzero r (eM j))
      (fun _ _ hs=>hs.1) (fun j=>hC (eM j)) χ
      (fun j v=>label j (gridCubeBase L (q+1) v)) hlabel
      (fun j=>sel (eM j)) (fun j=>hsel (eM j)) (fun j=>hseleq (eM j)) eQ
      (fun i v=>b (gridCubeCoordinates L (q+1) v i)) (by
        intro g i v
        exact congrArg (fun z=>b (z i)) (gridCubeCoordinates_smul L (q+1) g v))
      (affineDiskCentroidTarget a F J K hredK hzero r) (fun g _=>g.toAdd)
      (affineDiskCentroidTarget_equivariant a F J K hredK hzero r) (by
        intro s hs
        rcases hcover s hs with ⟨j,hj⟩ | hfix
        · exact Or.inl ⟨eM.symm j,by simpa using hj⟩
        · exact Or.inr hfix)
      (affineGridSideSet L (q+1)) (by
        intro i s v hv
        change b (gridCubeCoordinates L (q+1) v i)=_
        rw [show gridCubeCoordinates L (q+1) v i=(if s then Fin.last L else 0) from hv]
        cases s <;> simp [b,affineGridEndpointValue,affineFixedSignValue,hz]) (by
        intro i s v hv
        exact affineDiskCentroidTarget_inward_side a F J K hredK hzero
          (affineGridSideSet L (q+1) (i,s)) (eQ i) s (hside i s) r v hv)
    obtain ⟨φ,hφi,hφ⟩:=affineGridSlant_of_cell_primitive (r:=R) (d:=d) f t (2*n+2) L (q+1) b hb
      (affineMovingTupleProduct (2*a+1) n label)
      (affineGridBadComplex_smul (r:=R) (d:=d) f t (2*n+2) L (q+1)) Φ hΦi (by
        intro z hz
        have hh:=hΦ z hz
        have he:affineMixedListReference (2*a+1) n q
            (fun j v=>label j (gridCubeBase L (q+1) v))
            (fun i v=>b (gridCubeCoordinates L (q+1) v i))=
          tupleListCochain ((2*n+2)+(q+1)+1)
            (affineGridCubeSuspension b (affineMovingTupleProduct (2*a+1) n label) (q+1)):=by
          funext w
          exact affineMixedListReference_grid (2*a+1) n q L label b w
        exact (congrArg (fun u=>evalListCochain u z) he.symm).trans hh) (by rintro ⟨i,s⟩;exact hΦside i s)
    refine ⟨affineMovingNormalizedPrimitive (2*a+1) a (n+1) eM Prod.snd label φ,?_,?_⟩
    · intro g w
      have hnorm:=affineMovingNormalizedPrimitive_invariant (2*a+1) a (n+1) eM
        (fun g:Multiplicative (ZMod (2*a+1))=>g.toAdd) Prod.snd label φ
        (by intro h v;change h.toAdd+v.2=v.2+h.toAdd;exact add_comm _ _) (by
          intro j h v
          change vectorLinearCharacter _ _ _ (fun _=>h.toAdd+v.2)=_
          rw [show (fun _ : Fin 1=>h.toAdd+v.2)=(fun _ : Fin 1=>v.2)+(fun _ : Fin 1=>h.toAdd) by
            funext i;exact add_comm _ _,map_add]
          ) (Multiplicative.ofAdd g) w (by
            change φ (w.map (fun v=>(v.1,g+v.2)))=φ w
            simpa only [add_comm g] using hφi g w)
      change affineMovingNormalizedPrimitive (2*a+1) a (n+1) eM Prod.snd label φ
        (w.map (fun v=>(v.1,g+v.2)))=_ at hnorm
      simpa only [add_comm g] using hnorm
    · intro σ hσ
      symm
      apply affineMovingNormalizedPrimitive_boundary (2*a+1) a (n+1) (by omega) eM Prod.snd label φ
      rw [←affineMovingTupleProduct_list]
      exact (hφ σ hσ).symm
  · refine ⟨0,by simp,?_⟩
    intro σ hσ
    exact False.elim (hbad ⟨σ.colors,(affineDiskBadFace_top d f t σ).mp hσ⟩)

end AsymptoticSierksma
