module

public import AsymptoticSierksma.MatrixCompression

/-! The common compression as a linear map, ready to compose with word evaluation. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {F I J : Type*} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

/-- Left and right multiplication define a linear compression of matrices. -/
def matrixSandwichLinear (L : Matrix J I F) (R : Matrix I J F) :
    Matrix I I F →ₗ[F] Matrix J J F where
  toFun W := L * W * R
  map_add' W V := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c W := by simp [Matrix.smul_mul, Matrix.mul_smul]

/-- The common compression as one linear map on the full endomorphism space. -/
theorem exists_matrix_cyclic_compression_map {p a : ℕ} [CharP F p]
    (hp : p.Prime) (ha : a ≤ p) (A B : Matrix I I F)
    (hAB : A * B = 1) (hBA : B * A = 1) (hAp : A ^ p = 1) :
    let n := Module.finrank F (MatrixCompressionSpace p a A)
    ∃ E : Matrix I I F →ₗ[F] Matrix (Fin n) (Fin n) F,
      E 1 = 1 ∧
      (∀ W : Matrix I I F, E (matrixCyclicTrace p A B W) = 0) ∧
      (∀ W : Matrix I I F, (E W).rank ≤ W.rank) := by
  obtain ⟨L, R, hid, htrace, hrank⟩ :=
    exists_matrix_cyclic_compression hp ha A B hAB hBA hAp
  refine ⟨matrixSandwichLinear L R, ?_, htrace, hrank⟩
  change L * (1 : Matrix I I F) * R = 1
  simpa using hid

omit [Fintype J] [DecidableEq J] in
/-- A covariant family has zero compressed cyclic sum. This uses no
invariance condition on a word or on any additional tensor factor. -/
theorem compressed_covariant_family_sum {p : ℕ} {X : Type*}
    (A B : Matrix I I F) (W : X → Matrix I I F) (shift : ℕ → X → X)
    (hcov : ∀ j x, W (shift j x) = B ^ j * W x * A ^ j)
    (E : Matrix I I F →ₗ[F] Matrix J J F)
    (hE : ∀ V, E (matrixCyclicTrace p A B V) = 0) (x : X) :
    ∑ j ∈ Finset.range p, E (W (shift j x)) = 0 := by
  simp_rw [hcov]
  rw [← map_sum]
  exact hE (W x)

omit [Fintype I] [Fintype J] in
/-- Reference sums survive whenever their total is the identity. -/
theorem compressed_reference_sum {X : Type*} (s : Finset X)
    (W : X → Matrix I I F) (E : Matrix I I F →ₗ[F] Matrix J J F)
    (hE : E 1 = 1) (hW : ∑ x ∈ s, W x = 1) :
    ∑ x ∈ s, E (W x) = 1 := by
  rw [← map_sum, hW, hE]

end AsymptoticSierksma
