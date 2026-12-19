module
public import AsymptoticSierksma.AffineDiskRefinedSelectors
public import AsymptoticSierksma.AffineDiskRefinedFaces
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Literal evaluation of one Euclidean target coordinate, as a linear map. -/
def affineEuclideanCoordinate {I : Type*} [Fintype I] (i : I) :
    EuclideanSpace ℝ I→ₗ[ℝ]ℝ where
  toFun v:=v i
  map_add' _ _:=by simp
  map_smul' _ _:=by simp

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

/-- Strict original fixed-entry side signs imply membership of the exact
fixed target chart at every later centroid vertex on that same side. -/
theorem affineDiskCentroidTarget_fixed_side (B : Set K.geometry.Vertex) (j : J×F) (s : Bool)
    (hB : ∀v∈B,if s then K.geometry.point v (Sum.inr j.2,j.1)<0
      else 0<K.geometry.point v (Sum.inr j.2,j.1))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) :
    affineDiskCentroidTarget a F J K hred hzero r v∈affineFixedSignOpen a 1 F J j s := by
  have h := iteratedSideCarrier_linear_sign K B (affineEuclideanCoordinate (Sum.inr j.2,j.1))
    s hB (r+1) v hv
  cases s <;> exact h

/-- The same side condition in the positive-scale form consumed by the
mixed relative primitive. The scale is the actual coordinate magnitude. -/
theorem affineDiskCentroidTarget_inward_side (B : Set K.geometry.Vertex) (j : J×F) (s : Bool)
    (hB : ∀v∈B,if s then K.geometry.point v (Sum.inr j.2,j.1)<0
      else 0<K.geometry.point v (Sum.inr j.2,j.1))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) :
    ∃κ:ℝ,0<κ ∧ (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inr j.2) j.1=
      if s then -κ else κ := by
  have h := affineDiskCentroidTarget_fixed_side a F J K hred hzero B j s hB r v hv
  cases s
  · exact ⟨_,h,rfl⟩
  · exact ⟨-_,neg_pos.mpr h,by simp⟩

/-- Equality of all moving-color entries at the original side vertices
persists in the actual refined target, so no moving character becomes active. -/
theorem affineDiskCentroidTarget_moving_equal (B : Set K.geometry.Vertex)
    (hB : ∀v∈B,∀c d:ZMod (2*a+1),∀j:J,
      K.geometry.point v (Sum.inl c,j)=K.geometry.point v (Sum.inl d,j))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1))
    (c d : Fin 1→ZMod (2*a+1)) (j : J) :
    (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inl c) j=
      (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inl d) j :=
  iteratedSideCarrier_linear_eq K B
    (affineEuclideanCoordinate (Sum.inl (c default),j))
    (affineEuclideanCoordinate (Sum.inl (d default),j))
    (fun w hw=>hB w hw _ _ _) (r+1) v hv

theorem affineDiskCentroidTarget_moving_projection_zero (B : Set K.geometry.Vertex)
    (hB : ∀v∈B,∀c d:ZMod (2*a+1),∀j:J,
      K.geometry.point v (Sum.inl c,j)=K.geometry.point v (Sum.inl d,j))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) (j : J×CharacterIndex (2*a+1) 1 a) :
    affineMovingProjection a 1 F J j (affineDiskCentroidTarget a F J K hred hzero r v)=0 :=
  affineMovingProjection_zero_of_fixed a 1 F J j _
    (fun c d=>affineDiskCentroidTarget_moving_equal a F J K hred hzero B hB r v hv c d j.1)

end AsymptoticSierksma
