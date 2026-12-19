module
public import AsymptoticSierksma.BinaryProduct
public import AsymptoticSierksma.PrimeCountFromPrimitive
public import AsymptoticSierksma.CountSpecialization
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The binary functional kills the rooted genuine top coboundary in every
positive degree, without an even-degree restriction. -/
theorem binaryTensorTotal_topCoboundary (b : ℕ) (hb : 0<b)
    (v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1)) :
    binaryTensorTotal (Fin b)
      (rootedTensor (ZMod 2) (ZMod 2) b (topCoboundary (ZMod 2) (ZMod 2) b hb v))=0 := by
  obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm (ZMod 2) (ZMod 2) b hb v
  rw [hz]
  have he := LinearMap.congr_fun (binaryTensorTotal_comp_norm (Fin b)) z
  simpa only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.zero_apply] using he

/-- Every cochain cohomologous to a nonzero sign-cup multiple has an actual
nonzero rooted coefficient. This uses the same norm-killing functional as
the binary tensor evaluator. -/
theorem rooted_sign_support_nonempty (b : ℕ) (hb : 0<b)
    (u : OrderedJoinCochain (ZMod 2) (ZMod 2) b b)
    (η : ZMod 2) (hη : η≠0)
    (hcohomology : ∃v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1),
      u=η • signCupCochain b+topCoboundary (ZMod 2) (ZMod 2) b hb v) :
    ∃w : Fin b→ZMod 2,u (OrderedJoinFace.top (Fin.cons 0 w))≠0 := by
  let : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  obtain ⟨v,hv⟩ := hcohomology
  have he : binaryTensorTotal (Fin b) (rootedTensor (ZMod 2) (ZMod 2) b u)=η := by
    rw [hv,map_add,map_smul,map_add,map_smul,binaryTensorTotal_signCup,
      binaryTensorTotal_topCoboundary,smul_eq_mul,mul_one,add_zero]
  by_contra hw
  push Not at hw
  have hz : rootedTensor (ZMod 2) (ZMod 2) b u=0 := by
    rw [rootedTensor_apply]
    apply Finset.sum_eq_zero
    intro w hw'
    rw [hw w,zero_smul]
  rw [hz,map_zero] at he
  exact hη he.symm

/-- A supported sign-cup representative forces an actual unordered two-block
partition of the original vertex labels. No independent-shift family is needed. -/
theorem binary_partition_count_of_supported_cochain (b : ℕ) (hb : 0<b) {D : Type*}
    (f : RealSimplex (Fin (b+1))→D)
    (u : OrderedJoinCochain (ZMod 2) (ZMod 2) b b)
    (η : ZMod 2) (hη : η≠0)
    (hcohomology : ∃v : OrderedJoinCochain (ZMod 2) (ZMod 2) b (b-1),
      u=η • signCupCochain b+topCoboundary (ZMod 2) (ZMod 2) b hb v)
    (hsupport : ∀w : Fin b→ZMod 2,u (OrderedJoinFace.top (Fin.cons 0 w))≠0 →
      SuccessfulColoring (Fin (b+1)) (ZMod 2) f (Fin.cons 0 w)) :
    1≤tverbergPartitionCount b 2 f := by
  classical
  obtain ⟨w,hw⟩ := rooted_sign_support_nonempty b hb u η hη hcohomology
  rw [← zmod_partition_count_eq 2 b f]
  apply Finset.one_le_card.mpr
  refine ⟨coloringPartition (Fin.cons (0:ZMod 2) w),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Fin.cons (0:ZMod 2) w,?_,rfl⟩
  simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_zero]
  exact hsupport w hw

/-- Exact binary primitive-to-count interface in every positive dimension.
The primitive is an actual invariant list cochain on the zero-free subcomplex. -/
theorem binary_count_of_zeroFree_list_primitive (b : ℕ) (hb : 0<b) {D : Type*}
    (f : RealSimplex (Fin (b+1))→D→ℝ)
    (φ : List (Fin (b+1)×ZMod 2)→ZMod 2)
    (hinv : ∀σ : OrderedJoinFace b (b-1) (ZMod 2),
      zeroFreeOrderedFace b f (b-1) σ → ∀t : ZMod 2,
        φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ : OrderedJoinFace b b (ZMod 2),zeroFreeOrderedFace b f b σ →
      signCupCoefficient b σ.colors=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    1≤tverbergPartitionCount b 2 f := by
  obtain ⟨u,v,hu,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod 2) (ZMod 2) b hb f (signCupCochain b) φ hinv hprimitive
  apply binary_partition_count_of_supported_cochain b hb f u 1 one_ne_zero
  · refine ⟨-v,?_⟩
    rw [map_neg,one_smul]
    simpa only [sub_eq_add_neg] using hu
  · intro w hw
    exact hs (Fin.cons 0 w) hw

end AsymptoticSierksma
