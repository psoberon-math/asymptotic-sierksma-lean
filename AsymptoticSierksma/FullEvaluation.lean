module
public import AsymptoticSierksma.MatrixCompression
public import AsymptoticSierksma.MatrixNormalization
public import AsymptoticSierksma.WordDescent
public import AsymptoticSierksma.WordTranslation
public import AsymptoticSierksma.ReferenceInvariant

@[expose] public section
noncomputable section
open scoped BigOperators
open Fin.NatCast
namespace AsymptoticSierksma

/-- Dimension of the precise kernel/image quotient in Appendix A on the
polynomial space with two variables per pair. -/
abbrev cyclicCompressionDimension (p k : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank (ZMod p)
    (MatrixCompressionSpace p ((p-1)/2) (wordTranslationMatrix p k 1))

/-- A fixed rectangular sandwich is linear on square matrices. -/
def rectangularSandwich {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    (L : Matrix J I F) (R : Matrix I J F) : Matrix I I F →ₗ[F] Matrix J J F where
  toFun W := L * W * R
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- Finite residue sums in an arbitrary additive target. -/
theorem sum_fin_eq_sum_zmod_any {R : Type*} [AddCommMonoid R]
    (p : ℕ) [NeZero p] (f : ZMod p → R) :
    (∑ i : Fin p, f (i.val : ZMod p)) = ∑ x : ZMod p, f x := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (∑ i : Fin (n+1), f (↑i.val : Fin (n+1))) = ∑ x, f x
      simp only [Fin.cast_val_eq_self]
      rfl

/-- All algebraic assertions of cyclic evaluation, with the target dimension
equal to the actual kernel/image quotient. The two input identities say only
that A is the nonsingular invariant reference matrix. -/
theorem exists_evaluation_from_reference (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (A : Matrix (WordExponent p k) (WordExponent p k) (ZMod p))
    (hA : IsUnit A)
    (hInv : (wordTranslationMatrix p k 1).transpose * A *
      wordTranslationMatrix p k 1 = A)
    (hRef : (∑ w : (Fin k × Fin 2) → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then wordMatrix p k w else 0) = A) :
    ∃ E : ((Fin k × Fin 2) → ZMod p) →
        Matrix (Fin (cyclicCompressionDimension p k)) (Fin (cyclicCompressionDimension p k)) (ZMod p),
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  classical
  dsimp only [cyclicCompressionDimension]
  let T := wordTranslationMatrix p k 1
  have hT : IsUnit T := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨wordTranslationMatrix p k (-1), ?_⟩
    rw [← wordTranslationMatrix_add]
    simp
  have hTi : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hiT : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hTp : T ^ p = 1 := wordTranslationMatrix_one_pow_prime p k
  obtain ⟨L, R, hLR, hkill, hrank⟩ :=
    exists_matrix_cyclic_compression (F := ZMod p) (p := p) (a := (p-1)/2)
      (Fact.out : p.Prime) (by omega) T T⁻¹ hTi hiT hTp
  let C := (rectangularSandwich L R).comp (normalizeMatrix A)
  refine ⟨fun w => C (wordMatrix p k w), ?_, ?_, ?_, ?_⟩
  · intro w i
    rw [← map_sum, wordMatrix_sum_update_eq_zero, map_zero]
  · have he : (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then C (wordMatrix p k w) else 0) =
        C (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordMatrix p k w else 0) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro w hw
      split_ifs <;> simp
    rw [he, hRef]
    change L * normalizeMatrix A A * R = 1
    rw [normalizeMatrix_reference A hA, Matrix.mul_one, hLR]
  · intro w
    have hnorm :
        normalizeMatrix A (∑ t : ZMod p, wordMatrix p k (fun i => w i+t)) =
          matrixCyclicTrace p T T⁻¹ (normalizeMatrix A (wordMatrix p k w)) := by
      rw [← sum_fin_eq_sum_zmod_any p (fun t => wordMatrix p k (fun i => w i+t))]
      rw [show (∑ t : Fin p, wordMatrix p k (fun i => w i+(t.val : ZMod p))) =
          ∑ j ∈ Finset.range p, (T^j).transpose * wordMatrix p k w * T^j by
        simp_rw [wordMatrix_translate, ← wordTranslationMatrix_one_pow]
        exact Fin.sum_univ_eq_sum_range (fun j => (T^j).transpose * wordMatrix p k w * T^j) p]
      exact normalizeMatrix_cyclic_sum A T (wordMatrix p k w) p hA hT hInv
    rw [← map_sum]
    change L * normalizeMatrix A (∑ t : ZMod p, wordMatrix p k (fun i => w i+t)) * R = 0
    rw [hnorm]
    exact hkill _
  · intro w
    exact (hrank _).trans
      ((Matrix.rank_mul_le_right _ _).trans (wordMatrix_rank_le_one p k w))

/-- The complete algebraic cyclic evaluation map, for every odd prime and
every number of pairs. Its target has exactly the dimension of the manuscript's
kernel/image quotient. This theorem asserts all generator relations, reference
normalization, cyclic annihilation, and word rank bounds; the numerical lower
bound on the quotient dimension is a separate theorem. -/
theorem cyclic_evaluation_algebra (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ E : ((Fin k × Fin 2) → ZMod p) →
        Matrix (Fin (cyclicCompressionDimension p k)) (Fin (cyclicCompressionDimension p k)) (ZMod p),
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) :=
  exists_evaluation_from_reference p k hp (wordReferenceMatrix p k)
    (wordReferenceMatrix_isUnit p k hp) (wordReferenceMatrix_invariant p k) rfl

/-- Assembly from the algebraic evaluation and its separate quantitative
dimension estimate. The unconditional theorem in `CyclicEvaluation` supplies
this explicit premise using the certified tensor-block calculation. -/
theorem cyclic_evaluation_of_dimension_bound (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hdim : p ^ (2*k) ≤ 4 ^ (2*k) * cyclicCompressionDimension p k) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      p ^ (2*k) ≤ 4 ^ (2*k) * n ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  obtain ⟨E, hE⟩ := cyclic_evaluation_algebra p k hp
  exact ⟨cyclicCompressionDimension p k, E, hdim, hE⟩

end AsymptoticSierksma
