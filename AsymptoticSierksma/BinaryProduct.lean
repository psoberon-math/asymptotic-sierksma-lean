module
public import AsymptoticSierksma.SignRoot
public import AsymptoticSierksma.ProductRoot
public import AsymptoticSierksma.ProductEvaluation
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
set_option maxHeartbeats 800000
namespace AsymptoticSierksma

/-- The actual binary sign cup on every ordered top face. -/
def signCupCochain (b : ℕ) : OrderedJoinCochain (ZMod 2) (ZMod 2) b b :=
  ⟨fun σ => signCupCoefficient b σ.colors, by
    intro σ t
    simp only [signCupCoefficient, OrderedJoinFace.translate, signEdge_translate]⟩

/-- The binary total detects the actual rooted sign cup with value one. -/
theorem binaryTensorTotal_signCup (b : ℕ) :
    binaryTensorTotal (Fin b) (rootedTensor (ZMod 2) (ZMod 2) b (signCupCochain b)) = 1 := by
  letI : AddCommGroup (ColorTensor (ZMod 2) (Fin b) (ZMod 2)) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  change binaryTensorTotal (Fin b) (∑ w : Fin b → ZMod 2,
    signCupCoefficient b (Fin.cons 0 w) • wordTensor (ZMod 2) (Fin b) (ZMod 2) w) = 1
  simp_rw [signCupCoefficient_eq_rooted, Fin.cons_zero, Fin.cons_succ]
  rw [rootedSignProduct_sum, binaryTensorTotal_wordTensor]

/-- The same binary functional kills the whole cyclic norm operator. -/
theorem binaryTensorTotal_comp_norm (J : Type*) [Fintype J] [DecidableEq J] :
    (binaryTensorTotal J).comp
      (∑ t : ZMod 2, colorTensorTranslation (ZMod 2) (ZMod 2) J t) = 0 := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _
    (wordTensor_span_eq_top (ZMod 2) J (ZMod 2))).mpr
  rintro ⟨_,⟨w,rfl⟩⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    colorTensorTranslation_wordTensor, binaryTensorTotal_wordTensor, LinearMap.zero_apply]
  norm_num
  decide

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- Binary product word spaces allow arbitrary factor degrees. -/
abbrev BinaryProductSpace := ⨂[ZMod 2] i, ColorTensor (ZMod 2) (Fin (n i)) (ZMod 2)

def binaryProductWord (w : ∀ i, Fin (n i) → ZMod 2) : BinaryProductSpace n :=
  PiTensorProduct.tprod (ZMod 2) (fun i => wordTensor (ZMod 2) (Fin (n i)) (ZMod 2) (w i))

def binaryProductReference : BinaryProductSpace n :=
  PiTensorProduct.tprod (ZMod 2) (fun i =>
    rootedTensor (ZMod 2) (ZMod 2) (n i) (signCupCochain (n i)))

/-- The product of the actual binary total functionals. -/
def binaryProductTotal : BinaryProductSpace n →ₗ[ZMod 2] ZMod 2 :=
  (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2))).comp
    (PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i))))

@[simp] theorem binaryProductTotal_word (w : ∀ i, Fin (n i) → ZMod 2) :
    binaryProductTotal n (binaryProductWord n w) = 1 := by
  simp [binaryProductTotal, binaryProductWord, MultilinearMap.mkPiAlgebra_apply]

@[simp] theorem binaryProductTotal_reference :
    binaryProductTotal n (binaryProductReference n) = 1 := by
  simp only [binaryProductTotal, binaryProductReference, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebra_apply, binaryTensorTotal_signCup, Finset.prod_const_one]

/-- Arbitrary sums of partial norm images vanish under the same product map. -/
theorem binaryProductTotal_errors :
    productRootErrors (ZMod 2) (ZMod 2) I n ≤ LinearMap.ker (binaryProductTotal n) := by
  intro z hz
  have he := partialNorm_iSup_le_ker (fun i => binaryTensorTotal (Fin (n i)))
    (fun i => ∑ t : ZMod 2, colorTensorTranslation (ZMod 2) (ZMod 2) (Fin (n i)) t)
    (fun i => binaryTensorTotal_comp_norm (Fin (n i))) hz
  change (PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i)))) z = 0 at he
  change (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra (ZMod 2) I (ZMod 2)))
    ((PiTensorProduct.map (fun i => binaryTensorTotal (Fin (n i)))) z) = 0
  rw [he,map_zero]

/-- Matrix version of the binary evaluator, with actual target dimension one. -/
def binaryProductEvaluation : BinaryProductSpace n →ₗ[ZMod 2]
    Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun x := binaryProductTotal n x • 1
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

theorem binaryProductEvaluation_reference :
    binaryProductEvaluation n (binaryProductReference n) = 1 := by
  change binaryProductTotal n (binaryProductReference n) • (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 1
  rw [binaryProductTotal_reference,one_smul]

theorem binaryProductEvaluation_word_rank (w : ∀ i, Fin (n i) → ZMod 2) :
    (binaryProductEvaluation n (binaryProductWord n w)).rank ≤ 1 := by
  exact (Matrix.rank_le_card_width _).trans (by simp)

theorem binaryProductEvaluation_errors :
    productRootErrors (ZMod 2) (ZMod 2) I n ≤ LinearMap.ker (binaryProductEvaluation n) := by
  intro z hz
  have he := binaryProductTotal_errors n hz
  change binaryProductTotal n z = 0 at he
  change binaryProductTotal n z • (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0
  rw [he,zero_smul]

/-- Every nonzero reference multiple modulo the true partial norms has at
least one supporting term, uniformly in all binary factor dimensions. -/
theorem binary_product_support_lower_bound {Q : Type*} [Fintype Q]
    (word : Q → (∀ i, Fin (n i) → ZMod 2)) (c : Q → ZMod 2)
    (η : ZMod 2) (hη : η ≠ 0)
    (herror : ∃ z ∈ productRootErrors (ZMod 2) (ZMod 2) I n,
      (∑ q, c q • binaryProductWord n (word q)) = η • binaryProductReference n + z) :
    1 ≤ (coefficientSupport c).card := by
  letI : AddCommGroup (BinaryProductSpace n) := Module.addCommMonoidToAddCommGroup (ZMod 2)
  apply support_card_ge_of_scalar_identity 1 (binaryProductEvaluation n)
    (fun q => binaryProductWord n (word q)) c (fun q => binaryProductEvaluation_word_rank n (word q)) η hη
  obtain ⟨z,hz,he⟩ := herror
  have hz' : binaryProductEvaluation n z = 0 := binaryProductEvaluation_errors n hz
  rw [he,map_add,map_smul,binaryProductEvaluation_reference,hz',add_zero]

end AsymptoticSierksma
