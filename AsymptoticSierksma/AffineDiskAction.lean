module
public import AsymptoticSierksma.AffineDiskDimensions
public import AsymptoticSierksma.AffineDiskModelGeometry
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Genuine orthogonal relabeling of the Euclidean color coordinates. -/
def affineEuclideanRelabel {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) : EuclideanSpace ℝ (C × J) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (C × J) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr e (Equiv.refl _))

@[simp] theorem affineEuclideanRelabel_apply {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) (v : EuclideanSpace ℝ (C × J)) (c : C) (j : J) :
    affineEuclideanRelabel e v (c,j)=v (e.symm c,j) := rfl

theorem affineEuclideanRelabel_mem_reduced {C J : Type*} [Fintype C] [Fintype J]
    (e : Equiv.Perm C) (v : affineEuclideanReducedSpace C J) :
    affineEuclideanRelabel e v.val∈affineEuclideanReducedSpace C J := by
  intro j
  change (∑c,v.val (e.symm c,j))=0
  rw [Equiv.sum_comp e.symm (fun c=>v.val (c,j))]
  exact v.property j

def affineReducedRelabel {C J : Type*} [Fintype C] [Fintype J] (e : Equiv.Perm C) :
    affineEuclideanReducedSpace C J ≃ₗ[ℝ] affineEuclideanReducedSpace C J where
  toFun v := ⟨affineEuclideanRelabel e v.val,affineEuclideanRelabel_mem_reduced e v⟩
  invFun v := ⟨affineEuclideanRelabel e.symm v.val,affineEuclideanRelabel_mem_reduced e.symm v⟩
  left_inv v := by apply Subtype.ext; ext ⟨c,j⟩; simp
  right_inv v := by apply Subtype.ext; ext ⟨c,j⟩; simp
  map_add' v w := by apply Subtype.ext; exact (affineEuclideanRelabel e).map_add _ _
  map_smul' a v := by apply Subtype.ext; exact (affineEuclideanRelabel e).map_smul _ _

/-- The displayed fixed subspace is exactly the invariant part of the actual
reduced target under translation of the moving colors. -/
theorem affineEuclideanFixedSpace_iff {C F J : Type*}
    [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]
    (v : EuclideanSpace ℝ ((C ⊕ F) × J)) :
    v∈affineEuclideanFixedSpace C F J ↔
      v∈affineEuclideanReducedSpace (C ⊕ F) J ∧
        ∀t:C,affineEuclideanRelabel (affineDiskColorShift C F t) v=v := by
  constructor
  · rintro ⟨hsum,hfixed⟩
    refine ⟨hsum,?_⟩
    intro t
    ext ⟨c,j⟩
    cases c with
    | inl a => exact hfixed _ _ j
    | inr f => rfl
  · rintro ⟨hsum,hinv⟩
    refine ⟨hsum,?_⟩
    intro a b j
    have h := congrArg (fun w : EuclideanSpace ℝ ((C ⊕ F) × J) => w (Sum.inl b,j)) (hinv (b-a))
    simpa [affineEuclideanRelabel_apply,affineDiskColorShift] using h

/-- The decomposition intertwines the cyclic action with the reduced regular
action on the moving factor and the identity on the fixed factor. -/
theorem affineEuclideanSplit_equivariant {C F J : Type*}
    [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]
    (v : affineEuclideanReducedSpace (C ⊕ F) J) (t : C) :
    affineEuclideanSplit C F J (affineReducedRelabel (affineDiskColorShift C F t) v) =
      (affineReducedRelabel (Equiv.addRight t) (affineEuclideanSplit C F J v).1,
        (affineEuclideanSplit C F J v).2) := by
  apply Prod.ext
  · apply Subtype.ext
    ext ⟨c,j⟩
    change v.val (Sum.inl ((Equiv.addRight t).symm c),j) - (∑a:C,v.val (Sum.inl ((Equiv.addRight t).symm a),j))/(Fintype.card C:ℝ)=
      v.val (Sum.inl ((Equiv.addRight t).symm c),j) - (∑a:C,v.val (Sum.inl a,j))/(Fintype.card C:ℝ)
    rw [show (∑a:C,v.val (Sum.inl ((Equiv.addRight t).symm a),j))=(∑a:C,v.val (Sum.inl a,j)) from
      Equiv.sum_comp (Equiv.addRight t).symm (fun a=>v.val (Sum.inl a,j))]
  · apply Subtype.ext
    ext ⟨c,j⟩
    cases c <;> rfl

/-- Actual affine sections respect the same orthogonal color action. -/
theorem affineSarkariaEuclideanMap_equivariant {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (e : Equiv.Perm C) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x (permuteDeletedJoin I C e z)=
      affineEuclideanRelabel e (affineSarkariaEuclideanMap x z) := by
  ext ⟨c,j⟩
  exact affineSarkariaEuclideanMap_permute x e z c j

end AsymptoticSierksma
