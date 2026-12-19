module
public import AsymptoticSierksma.AffineDiskSpaces
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic

/-! Explicit moving/fixed decomposition and dimensions of the reduced affine target. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Sum the color coordinates in each block. -/
def affineColorSum (C J : Type*) [Fintype C] : (C→J→ℝ)→ₗ[ℝ](J→ℝ) where
  toFun v j := ∑c,v c j
  map_add' := by intro v w;funext j;simp [Finset.sum_add_distrib]
  map_smul' := by intro a v;funext j;simp [← Finset.mul_sum]

/-- Reduced arrays of colors, before the Euclidean coordinate identification. -/
abbrev affineReducedSpace (C J : Type*) [Fintype C] := (affineColorSum C J).ker

@[simp] theorem mem_affineReducedSpace {C J : Type*} [Fintype C] (v:C→J→ℝ) :
    v∈affineReducedSpace C J ↔ ∀j,∑c,v c j=0 := by
  simp [affineReducedSpace,LinearMap.mem_ker,affineColorSum,funext_iff]

theorem affineColorSum_surjective (C J : Type*) [Fintype C] [Nonempty C] :
    Function.Surjective (affineColorSum C J) := by
  classical
  let c₀:C := Classical.choice inferInstance
  intro v
  refine ⟨Pi.single c₀ v,?_⟩
  ext j
  simp [affineColorSum,Pi.single_apply,ite_apply]

theorem finrank_affineReducedSpace (C J : Type*) [Fintype C] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineReducedSpace C J)=(Fintype.card C-1)*Fintype.card J := by
  have h := (affineColorSum C J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (affineColorSum_surjective C J),finrank_top] at h
  simp only [Module.finrank_pi,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  rw [Nat.sub_mul,Nat.one_mul]
  exact Nat.eq_sub_of_add_eq (by simpa [add_comm] using h)

/-- Mean of the moving color coordinates. -/
def affineMovingMean (C F J : Type*) [Fintype C] (v:(C⊕F)→J→ℝ) (j:J) : ℝ :=
  (∑c,v (Sum.inl c) j)/(Fintype.card C:ℝ)

/-- Subtract the moving mean and retain the fixed coordinates. -/
def affineReducedSplit (C F J : Type*) [Fintype C] [Fintype F] [Nonempty C] :
    affineReducedSpace (C⊕F) J ≃ₗ[ℝ] (affineReducedSpace C J) × (F→J→ℝ) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine {
    toFun := fun v=>
      (⟨fun c j=>v.val (Sum.inl c) j-affineMovingMean C F J v.val j,?_⟩,
        fun f j=>v.val (Sum.inr f) j)
    invFun := fun v=>⟨Sum.elim
      (fun c j=>v.1.val c j-(∑f,v.2 f j)/(Fintype.card C:ℝ)) v.2,?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · apply (mem_affineReducedSpace _).mpr
    intro j
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,affineMovingMean]
    rw [mul_div_cancel₀ _ hc,sub_self]
  · intro v w
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      simp only [Prod.fst_add,Submodule.coe_add,Pi.add_apply,affineMovingMean,Finset.sum_add_distrib]
      ring
    · rfl
  · intro a v
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      simp only [Prod.smul_fst,RingHom.id_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,affineMovingMean,← Finset.mul_sum]
      ring
    · rfl

  · apply (mem_affineReducedSpace _).mpr
    intro j
    have hv := (mem_affineReducedSpace _).mp v.1.property j
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv]
    rw [mul_div_cancel₀ _ hc]
    ring
  · intro v
    apply Subtype.ext
    funext c j
    have hv := (mem_affineReducedSpace _).mp v.property j
    simp only [Fintype.sum_sum_type] at hv
    cases c with
    | inl c =>
      simp only [Sum.elim_inl,affineMovingMean]
      rw [sub_sub,← add_div,hv,zero_div,sub_zero]
    | inr f => rfl
  · intro v
    apply Prod.ext
    · apply Subtype.ext
      funext c j
      have hv := (mem_affineReducedSpace _).mp v.1.property j
      simp only [Sum.elim_inl,affineMovingMean,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv]
      rw [mul_div_cancel₀ _ hc]
      ring
    · rfl

/-- Fixed Euclidean arrays are freely parameterized by their fixed-color entries. -/
def affineEuclideanFixedEquiv (C F J : Type*) [Fintype C] [Fintype F] [Fintype J]
    [Nonempty C] : affineEuclideanFixedSpace C F J ≃ₗ[ℝ] (F→J→ℝ) := by
  classical
  have hc : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  refine {
    toFun := fun v f j=>v.val (Sum.inr f,j)
    invFun := fun h=>⟨WithLp.toLp 2 (fun cj=>(Sum.elim
      (fun (_:C)=>-(∑f,h f cj.2)/(Fintype.card C:ℝ)) (fun f=>h f cj.2)) cj.1),?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro v w
    rfl
  · intro a v
    rfl
  · constructor
    · intro j
      change (∑c:C⊕F,Sum.elim (fun _ : C=>-(∑f,h f j)/(Fintype.card C:ℝ))
        (fun f=>h f j) c)=0
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hc]
      ring
    · intro a b j
      rfl
  · intro v
    apply Subtype.ext
    ext ⟨c,j⟩
    cases c with
    | inr f => rfl
    | inl c =>
      change -(∑f,v.val (Sum.inr f,j))/(Fintype.card C:ℝ)=v.val (Sum.inl c,j)
      have hv := v.property.1 j
      rw [Fintype.sum_sum_type] at hv
      have hs : (∑a:C,v.val (Sum.inl a,j))=(Fintype.card C:ℝ)*v.val (Sum.inl c,j) := by
        calc
          _ = ∑a:C,v.val (Sum.inl c,j) := Finset.sum_congr rfl (fun a _=>v.property.2 a c j)
          _ = _ := by simp
      rw [hs] at hv
      apply (div_eq_iff hc).mpr
      linarith
  · intro h
    rfl

theorem finrank_affineEuclideanFixedSpace (C F J : Type*)
    [Fintype C] [Fintype F] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineEuclideanFixedSpace C F J)=Fintype.card F*Fintype.card J := by
  rw [(affineEuclideanFixedEquiv C F J).finrank_eq]
  simp [Module.finrank_pi_fintype,Module.finrank_pi]

/-- Flattening the displayed color/block indices identifies the actual
Euclidean reduced subspace with the raw zero-sum coordinate kernel. -/
def affineEuclideanReducedEquiv (C J : Type*) [Fintype C] [Fintype J] :
    affineEuclideanReducedSpace C J ≃ₗ[ℝ] affineReducedSpace C J where
  toFun v := ⟨fun c j=>v.val (c,j),(mem_affineReducedSpace _).mpr v.property⟩
  invFun v := ⟨WithLp.toLp 2 (fun cj=>v.val cj.1 cj.2),(mem_affineReducedSpace _).mp v.property⟩
  left_inv v := by apply Subtype.ext;ext; rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

theorem finrank_affineEuclideanReducedSpace (C J : Type*)
    [Fintype C] [Fintype J] [Nonempty C] :
    Module.finrank ℝ (affineEuclideanReducedSpace C J)=(Fintype.card C-1)*Fintype.card J := by
  rw [(affineEuclideanReducedEquiv C J).finrank_eq]
  exact finrank_affineReducedSpace C J

@[simp] theorem affineReducedSplit_moving_apply (C F J : Type*)
    [Fintype C] [Fintype F] [Nonempty C] (v:affineReducedSpace (C⊕F) J) (c:C) (j:J) :
    ((affineReducedSplit C F J v).1: C→J→ℝ) c j=
      v.val (Sum.inl c) j-affineMovingMean C F J v.val j := rfl

@[simp] theorem affineReducedSplit_fixed_apply (C F J : Type*)
    [Fintype C] [Fintype F] [Nonempty C] (v:affineReducedSpace (C⊕F) J) (f:F) (j:J) :
    (affineReducedSplit C F J v).2 f j=v.val (Sum.inr f) j := rfl

/-- Explicit decomposition of the actual Euclidean reduced target into its
moving reduced-regular block and fixed block. -/
def affineEuclideanSplit (C F J : Type*) [Fintype C] [Fintype F] [Fintype J]
    [Nonempty C] : affineEuclideanReducedSpace (C⊕F) J ≃ₗ[ℝ]
      (affineEuclideanReducedSpace C J) × (affineEuclideanFixedSpace C F J) :=
  (affineEuclideanReducedEquiv (C⊕F) J).trans
    ((affineReducedSplit C F J).trans
      ((affineEuclideanReducedEquiv C J).symm.prodCongr
        (affineEuclideanFixedEquiv C F J).symm))

/-- Moving dimension for p cyclic colors, repeated in d+1 coordinate blocks. -/
theorem finrank_affineDiskMoving (p d : ℕ) [NeZero p] :
    Module.finrank ℝ (affineEuclideanReducedSpace (ZMod p) (Option (Fin d)))=
      (p-1)*(d+1) := by
  rw [finrank_affineEuclideanReducedSpace]
  simp [ZMod.card]

/-- Fixed dimension for the r−p fixed colors, repeated in d+1 blocks. -/
theorem finrank_affineDiskFixed (p r d : ℕ) [NeZero p] :
    Module.finrank ℝ (affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))=
      (r-p)*(d+1) := by
  rw [finrank_affineEuclideanFixedSpace]
  simp

/-- The full target has exactly the critical affine dimension. -/
theorem finrank_affineDiskTotal (p r d : ℕ) [NeZero p] (hpr:p≤r) :
    Module.finrank ℝ (affineEuclideanReducedSpace (ZMod p⊕Fin (r-p)) (Option (Fin d)))=
      (r-1)*(d+1) := by
  rw [finrank_affineEuclideanReducedSpace]
  simp only [Fintype.card_sum,Fintype.card_fin,ZMod.card,Fintype.card_option]
  rw [Nat.add_sub_of_le hpr]

/-- The fixed dimension is n−m, including the point-disk case r=p. -/
theorem finrank_affineDiskFixed_eq_difference (p r d : ℕ) [NeZero p] (hpr:p≤r) :
    Module.finrank ℝ (affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)))=
      (r-1)*(d+1)-(p-1)*(d+1) := by
  rw [finrank_affineDiskFixed]
  have hp := NeZero.pos p
  have he : r-1=(p-1)+(r-p) := by omega
  rw [he,Nat.add_mul,Nat.add_sub_cancel_left]

end AsymptoticSierksma
