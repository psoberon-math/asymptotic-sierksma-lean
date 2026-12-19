module
public import AsymptoticSierksma.AffineDiskAction
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Change the color names of an actual barycentric deleted-join point. -/
def reindexDeletedJoin {I C C' : Type*} [Fintype I] [Fintype C] [Fintype C']
    (e : C ≃ C') (z : DeletedJoin I C) : DeletedJoin I C' :=
  ⟨⟨fun ic=>z.val.val (ic.1,e.symm ic.2),by
    constructor
    · intro ic; exact z.val.property.1 _
    · rw [Fintype.sum_prod_type]
      calc
        _ = ∑i:I,∑c:C,z.val.val (i,c) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Equiv.sum_comp e.symm (fun c=>z.val.val (i,c))
        _ = 1 := by rw [←Fintype.sum_prod_type];exact z.val.property.2⟩,by
    intro i c d hcd
    exact z.property i (e.symm c) (e.symm d) (fun h=>hcd (e.symm.injective h))⟩

@[simp] theorem colorMass_reindexDeletedJoin {I C C' : Type*}
    [Fintype I] [Fintype C] [Fintype C'] (e : C ≃ C') (z : DeletedJoin I C) (c : C') :
    colorMass I C' (reindexDeletedJoin e z) c=colorMass I C z (e.symm c) := rfl

@[simp] theorem colorPoint_reindexDeletedJoin {I C C' : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (e : C ≃ C') (z : DeletedJoin I C) (c : C') :
    colorPoint I C' (reindexDeletedJoin e z) c=colorPoint I C z (e.symm c) := by
  by_cases hc : colorMass I C z (e.symm c)=0
  · simp [colorPoint,hc]
  · apply Subtype.ext
    funext i
    apply mul_left_cancel₀ hc
    have h := colorMass_mul_colorPoint I C' (reindexDeletedJoin e z) c i
    rw [colorMass_reindexDeletedJoin] at h
    exact h.trans (colorMass_mul_colorPoint I C z (e.symm c) i).symm

theorem geometricTestMap_reindex {I C C' D : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (f : RealSimplex I → D → ℝ) (e : C ≃ C') (z : DeletedJoin I C) :
    geometricTestMap I C' D f (reindexDeletedJoin e z)=
      fun c=>geometricTestMap I C D f z (e.symm c) := by
  have hv : deletedJoinTestValues I C' D f (reindexDeletedJoin e z)=
      fun c=>deletedJoinTestValues I C D f z (e.symm c) := by
    funext c j
    change colorMass I C' (reindexDeletedJoin e z) c *
      augmentedValue I D f (colorPoint I C' (reindexDeletedJoin e z) c) j=_
    rw [colorMass_reindexDeletedJoin,colorPoint_reindexDeletedJoin]
    rfl
  funext c j
  simp only [geometricTestMap,hv,centerValues]
  rw [Equiv.sum_comp e.symm (fun c=>deletedJoinTestValues I C D f z c j)]
  rw [Fintype.card_congr e]

/-- Proper-skeleton zero-freeness transports without changing original positions. -/
theorem affine_properSkeleton_zeroFree_colorEquiv {I C C' D : Type*}
    [Fintype I] [Fintype C] [Fintype C'] [Nonempty I]
    (x : I → D → ℝ) (e : C ≃ C')
    (hzero : ∀z : DeletedJoin I C',(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C' D (affineSimplexMap x) z≠0) :
    ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0 := by
  intro z hz hmap
  apply hzero (reindexDeletedJoin e z)
  · obtain ⟨i,hi⟩ := hz
    exact ⟨i,fun c=>hi (e.symm c)⟩
  · rw [geometricTestMap_reindex,hmap]
    rfl

/-- The moving cyclic orbit plus the fixed colors are exactly r labeled colors. -/
def affineDiskColorEquivFin (p r : ℕ) [NeZero p] (hpr : p≤r) :
    (ZMod p ⊕ Fin (r-p)) ≃ Fin r :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,ZMod.card,Fintype.card_fin];omega)

end AsymptoticSierksma
