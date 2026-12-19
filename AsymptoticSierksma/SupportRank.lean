module

public import AsymptoticSierksma.TensorEvaluation
public import AsymptoticSierksma.RootedCochains
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank bounds for the support of a genuine finite cochain expansion. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {F I J K : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]

/-- Subadditivity of finite matrix rank. -/
theorem matrix_rank_add_le (A B : Matrix J K F) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Multiplying a matrix by a scalar cannot increase its rank. -/
theorem matrix_rank_smul_le (c : F) (A : Matrix J K F) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- A sum of rank-at-most-one terms has rank at most the number of terms. -/
theorem matrix_rank_sum_le_card (s : Finset I) (A : I → Matrix J K F)
    (hA : ∀ i ∈ s, (A i).rank ≤ 1) : (∑ i ∈ s, A i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (matrix_rank_add_le _ _).trans
      (by have hi' := hA i (Finset.mem_insert_self i s)
          have hs := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
          omega)

/-- Support means the actual set of nonzero coefficients. -/
def coefficientSupport (c : I → F) : Finset I := by
  classical
  exact Finset.univ.filter fun i => c i ≠ 0

/-- Zero coefficients contribute nothing, so only supported words count. -/
theorem matrix_rank_weighted_sum_le_support (c : I → F) (A : I → Matrix J K F)
    (hA : ∀ i, (A i).rank ≤ 1) :
    (∑ i, c i • A i).rank ≤ (coefficientSupport c).card := by
  classical
  have he : (∑ i, c i • A i) = ∑ i ∈ coefficientSupport c, c i • A i := by
    symm
    unfold coefficientSupport
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hc : c i = 0 := by simpa [coefficientSupport] using hni
    simp [hc]
  rw [he]
  exact matrix_rank_sum_le_card _ _ (fun i _ => (matrix_rank_smul_le _ _).trans (hA i))

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Any finite expansion evaluated to a nonzero scalar identity has at least
as many supported terms as the target dimension. -/
theorem support_card_ge_of_scalar_identity (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (hvalue : E (∑ i, c i • word i) = η • 1) :
    n ≤ (coefficientSupport c).card := by
  have h := matrix_rank_weighted_sum_le_support c (fun i => E (word i)) hword
  have he : (∑ i, c i • E (word i)) = η • 1 := by
    simpa only [map_sum, map_smul] using hvalue
  rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hη), Matrix.rank_one, Fintype.card_fin] at h
  exact h

/-- A proved error in a norm image is enough: the evaluator needs no
invariance hypothesis on the expanded cochain or on the norm's preimage. -/
theorem support_card_ge_of_norm_error (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (reference : V) (hreference : E reference = 1)
    (norm : V →ₗ[F] V) (hnorm : ∀ z, E (norm z) = 0)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (herror : ∃ z, (∑ i, c i • word i) - η • reference = norm z) :
    n ≤ (coefficientSupport c).card := by
  obtain ⟨z,hz⟩ := herror
  apply support_card_ge_of_scalar_identity n E word c hword η hη
  have h := congrArg E hz
  rw [map_sub, map_smul, hreference, hnorm] at h
  exact sub_eq_zero.mp h

/-- A supported expansion has the same rank bound whenever its error lies
in any explicitly annihilated submodule, including the sum of partial norm images. -/
theorem support_card_ge_of_submodule_error (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (reference : V) (hreference : E reference = 1)
    (errors : Submodule F V) (herrors : errors ≤ LinearMap.ker E)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (herror : (∑ i, c i • word i) - η • reference ∈ errors) :
    n ≤ (coefficientSupport c).card := by
  apply support_card_ge_of_scalar_identity n E word c hword η hη
  have h := herrors herror
  change E ((∑ i, c i • word i) - η • reference) = 0 at h
  rw [map_sub, map_smul, hreference] at h
  exact sub_eq_zero.mp h

/-- The cyclic evaluator converts an actual norm error of a word expansion
into the manuscript's quantitative support lower bound. -/
theorem cyclic_support_bound_of_norm_error (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ((Fin k × Fin 2) → ZMod p) → ZMod p) (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
      (∑ w, c w • wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
        η • (∑ w : (Fin k × Fin 2) → ZMod p,
          if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
          then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) +
      ∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) :
    p^(2*k) ≤ 4^(2*k) * (coefficientSupport c).card := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_tensor p k hp
  have hcard : n ≤ (coefficientSupport c).card := by
    apply support_card_ge_of_scalar_identity n E
      (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) c hrank η hη
    obtain ⟨z,hz⟩ := herror
    rw [hz, map_add, map_smul, href, hnorm, add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

/-- Rational form of the support bound for the exact same coefficient support. -/
theorem cyclic_support_bound_of_norm_error_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ((Fin k × Fin 2) → ZMod p) → ZMod p) (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
      (∑ w, c w • wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
        η • (∑ w : (Fin k × Fin 2) → ZMod p,
          if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
          then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) +
      ∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) :
    ((p : ℚ)/4)^(2*k) ≤ ((coefficientSupport c).card : ℚ) :=
  (nat_rank_bound_iff_rational p (2*k) _).mp
    (cyclic_support_bound_of_norm_error p k hp c η hη herror)

/-- Support of the actual rooted orbit-facet coefficients of a top cochain. -/
def rootedCoefficientSupport (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) (u : OrderedJoinCochain F H b b) : Finset (Fin b → H) :=
  coefficientSupport (fun w => u (OrderedJoinFace.top (Fin.cons (0 : H) w)))

/-- A genuine top coboundary does not affect the scalar-identity evaluation.
This applies to every top cochain in the stated class, with no extra invariance
beyond being a cochain on the actual orbit cells. -/
theorem rooted_support_card_ge_of_coboundary (H : Type*) [AddCommGroup H] [Fintype H]
    (b n : ℕ)
    (E : ColorTensor F (Fin (b+1)) H →ₗ[F] Matrix (Fin n) (Fin n) F)
    (u reference : OrderedJoinCochain F H (b+1) (b+1))
    (hreference : E (rootedTensor F H (b+1) reference) = 1)
    (hnorm : ∀ z, E (∑ t : H, colorTensorTranslation F H (Fin (b+1)) t z) = 0)
    (hword : ∀ w, (E (wordTensor F (Fin (b+1)) H w)).rank ≤ 1)
    (η : F) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain F H (b+1) b,
      u = η • reference + joinCoboundary F H (b+1) b v) :
    n ≤ (rootedCoefficientSupport F H (b+1) u).card := by
  letI : AddCommGroup (ColorTensor F (Fin (b+1)) H) :=
    Module.addCommMonoidToAddCommGroup F
  apply support_card_ge_of_scalar_identity n E (wordTensor F (Fin (b+1)) H)
    (fun w => u (OrderedJoinFace.top (Fin.cons (0 : H) w))) hword η hη
  change E (rootedTensor F H (b+1) u) = η • 1
  obtain ⟨v,hv⟩ := hcohomology
  obtain ⟨z,hz⟩ := rooted_coboundary_is_norm F H b v
  rw [hv, map_add, map_smul, map_add, map_smul, hreference, hz, hnorm, add_zero]

end AsymptoticSierksma
