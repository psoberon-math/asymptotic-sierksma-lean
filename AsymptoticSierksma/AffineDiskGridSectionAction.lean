module
public import AsymptoticSierksma.AffineDiskGridSection
public import AsymptoticSierksma.AffineDiskGridAction
public import AsymptoticSierksma.AffineDiskTargetAction
@[expose] public section
noncomputable section
open scoped Classical
namespace AsymptoticSierksma

@[simp] theorem affineGridOutputPosition_smul {L m q : ℕ} {C : Type*}
    [AddCommGroup C] (g : Multiplicative C)
    (v : affineGridCubeSlots L (Fin (m+1)×C) q) :
    affineGridOutputPosition (g • v)=affineGridOutputPosition v := by
  apply Fin.ext
  simp [affineGridOutputPosition]

/-- The score selection respects translation even when its chosen orbit is fixed. -/
theorem affineDiskSelectedColor_equivariant {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I→D→ℝ) (i : I) (state : Option (affineEuclideanFixedSpace C F (Option D)))
    (a t : C) :
    affineDiskSelectedColor x i state (a+t)=
      affineDiskColorShift C F t (affineDiskSelectedColor x i state a) := by
  cases state with
  | none => rfl
  | some v => simpa only [affineDiskSelectedColor_boundary] using
      affineDiskBoundaryColor_equivariant x i v a t

/-- Relabeling the actual color has exactly the Euclidean representation action. -/
theorem affineSarkariaEuclideanVertex_relabel {I C D : Type*}
    [Fintype C] [Fintype D] (x : I→D→ℝ) (i : I) (c : C) (e : Equiv.Perm C) :
    affineSarkariaEuclideanVertex x i (e c)=
      affineEuclideanRelabel e (affineSarkariaEuclideanVertex x i c) := by
  ext ⟨a,j⟩
  change affineAugmentedVertex x i j*((if a=e c then 1 else 0)-1/(Fintype.card C:ℝ))=
    affineAugmentedVertex x i j*((if e.symm a=c then 1 else 0)-1/(Fintype.card C:ℝ))
  congr 3
  exact propext ⟨fun h => by rw [h]; simp, fun h => by rw [←h]; simp⟩

/-- The globally defined concrete grid section is genuinely equivariant for
all independent output shifts; no simplex-specific choices enter this identity. -/
theorem affineGridSectionVertex_equivariant {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (t : Fin (m+q+1)→ZMod p) (g : Multiplicative (ZMod p))
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q) :
    affineGridSectionVertex x e t (g • v)=
      affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g.toAdd)
        (affineGridSectionVertex x e t v) := by
  simp only [affineGridSectionVertex,gridCubeCoordinates_smul,
    affineGridOutputPosition_smul,gridCubeBase_smul]
  split
  · rw [show g.toAdd+(gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v)=
        ((gridCubeBase (L+4) q v).2+t (affineGridOutputPosition v))+g.toAdd by abel]
    rw [affineDiskSelectedColor_equivariant,affineSarkariaEuclideanVertex_relabel]
  · rw [map_neg]
    congr 1
    exact ((affineEuclideanFixedSpace_iff _).mp
      (affineGridVertexDirection e (gridCubeCoordinates (L+4) q v)).property).2 g.toAdd |>.symm

end AsymptoticSierksma
