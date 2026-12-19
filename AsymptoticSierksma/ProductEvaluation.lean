module

public import AsymptoticSierksma.PartialNorm
public import AsymptoticSierksma.SupportRank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! Products of the same certified factor evaluators, including word ranks and partial norms. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
  {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Matrix of a tensor product in the actual dependent product basis. -/
def dependentTensorMatrix (A : ∀ i, Matrix (α i) (α i) F) : Matrix (∀ i, α i) (∀ i, α i) F :=
  fun x y => ∏ i, A i (x i) (y i)

/-- Entry evaluation is a linear map. -/
def matrixEntry {J : Type*} (x y : J) : Matrix J J F →ₗ[F] F where
  toFun A := A x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor matrix is multilinear in its matrix factors. -/
def dependentTensorMatrixMultilinear :
    MultilinearMap F (fun i => Matrix (α i) (α i) F) (Matrix (∀ i, α i) (∀ i, α i) F) :=
  MultilinearMap.pi fun x => MultilinearMap.pi fun y =>
    (MultilinearMap.mkPiAlgebra F I F).compLinearMap (fun i => matrixEntry (x i) (y i))

@[simp] theorem dependentTensorMatrixMultilinear_apply (A : ∀ i, Matrix (α i) (α i) F) :
    dependentTensorMatrixMultilinear A = dependentTensorMatrix A := rfl

/-- The tensor product of identities is the identity, including an empty factor set. -/
@[simp] theorem dependentTensorMatrix_one :
    dependentTensorMatrix (fun i => (1 : Matrix (α i) (α i) F)) = 1 := by
  classical
  ext x y
  simp only [dependentTensorMatrix, Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A rank-at-most-one matrix is an actual outer product. Zero matrices and
zero-dimensional index sets are included. -/
theorem matrix_eq_vecMulVec_of_rank_le_one {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J F) (hA : A.rank ≤ 1) :
    ∃ u v : J → F, A = Matrix.vecMulVec u v := by
  have hr : Module.finrank F (LinearMap.range A.mulVecLin) ≤ 1 := hA
  obtain ⟨u,hu⟩ := (finrank_le_one_iff (K:=F) (V:=LinearMap.range A.mulVecLin)).mp hr
  have hcol (j : J) : (fun i => A i j) ∈ LinearMap.range A.mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  choose v hv using fun j => hu ⟨fun i => A i j, hcol j⟩
  refine ⟨u.val,v,?_⟩
  ext i j
  have h := congrArg (fun z : LinearMap.range A.mulVecLin => z.val i) (hv j)
  simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    mul_comm] using h.symm

/-- Tensoring any finite family of rank-at-most-one matrices still has rank
at most one; the proof uses actual outer-product factorizations. -/
theorem dependentTensorMatrix_rank_le_one (A : ∀ i, Matrix (α i) (α i) F)
    (hA : ∀ i, (A i).rank ≤ 1) : (dependentTensorMatrix A).rank ≤ 1 := by
  choose u v huv using fun i => matrix_eq_vecMulVec_of_rank_le_one (A i) (hA i)
  have he : dependentTensorMatrix A =
      Matrix.vecMulVec (fun x => ∏ i, u i (x i)) (fun y => ∏ i, v i (y i)) := by
    ext x y
    simp only [dependentTensorMatrix, huv, Matrix.vecMulVec_apply, Finset.prod_mul_distrib]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

variable {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module F (M i)]

/-- A single product evaluator built from the same fixed factor maps. -/
def productMatrixEvaluation (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) :
    (⨂[F] i, M i) →ₗ[F] Matrix (∀ i, α i) (∀ i, α i) F :=
  (PiTensorProduct.lift dependentTensorMatrixMultilinear).comp (PiTensorProduct.map E)

@[simp] theorem productMatrixEvaluation_tprod
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (x : ∀ i, M i) :
    productMatrixEvaluation E (PiTensorProduct.tprod F x) =
      dependentTensorMatrix (fun i => E i (x i)) := by
  simp [productMatrixEvaluation]

/-- The product reference is sent to the identity. -/
theorem productMatrixEvaluation_reference
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (reference : ∀ i, M i)
    (href : ∀ i, E i (reference i) = 1) :
    productMatrixEvaluation E (PiTensorProduct.tprod F reference) = 1 := by
  simp only [productMatrixEvaluation_tprod, href, dependentTensorMatrix_one]

/-- Every word in the product expansion contributes rank at most one. -/
theorem productMatrixEvaluation_word_rank
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F) (x : ∀ i, M i)
    (hx : ∀ i, (E i (x i)).rank ≤ 1) :
    (productMatrixEvaluation E (PiTensorProduct.tprod F x)).rank ≤ 1 := by
  rw [productMatrixEvaluation_tprod]
  exact dependentTensorMatrix_rank_le_one _ hx

/-- All sums of partial-norm errors vanish under this same matrix evaluator. -/
theorem productMatrixEvaluation_partialNorm_kernel
    (E : ∀ i, M i →ₗ[F] Matrix (α i) (α i) F)
    (T : ∀ i, M i →ₗ[F] M i) (h : ∀ i, (E i).comp (T i) = 0) :
    (⨆ i, LinearMap.range (tensorPartialMap i (T i))) ≤
      LinearMap.ker (productMatrixEvaluation E) := by
  intro z hz
  have he := partialNorm_iSup_le_ker E T h hz
  change (PiTensorProduct.map E) z = 0 at he
  change (PiTensorProduct.lift dependentTensorMatrixMultilinear) ((PiTensorProduct.map E) z) = 0
  rw [he, map_zero]

end AsymptoticSierksma
