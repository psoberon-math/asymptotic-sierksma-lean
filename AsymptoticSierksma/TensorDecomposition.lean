module
public import AsymptoticSierksma.BlockDecomposition
public import AsymptoticSierksma.JordanExistence
public import AsymptoticSierksma.TensorDifference
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.CharP.Lemmas
/-!
# Tensoring a finite Jordan decomposition

Finite-product distribution transfers a blockwise compression estimate to
an arbitrary bounded nilpotent operator. The blockwise premise remains
explicit until the scalar tensor calculation is supplied.
-/

@[expose] public section
noncomputable section
open Module LinearMap
open scoped TensorProduct
namespace AsymptoticSierksma
variable {F M N V : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] [AddCommGroup V] [Module F V]

lemma nilpotent_one_add_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (A : Module.End F M) (hA : A^p=0) : (1+A)^p = 1 := by
  nontriviality M
  have hp0 : (p : Module.End F M) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F M) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [add_pow_char_of_commute p (Commute.one_left A),one_pow,hA,add_zero]

lemma tensorDifference_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (A : Module.End F M) (B : Module.End F N) (hA : A^p=0) (hB : B^p=0) :
    (tensorDifference A B)^p=0 := by
  nontriviality (M ⊗[F] N)
  have hp0 : (p : Module.End F (M ⊗[F] N)) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F (M ⊗[F] N)) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [tensorDifference,sub_pow_char_of_commute p (Commute.one_right _),
    TensorProduct.map_pow, nilpotent_one_add_pow p A hA, nilpotent_one_add_pow p B hB,
    TensorProduct.map_one,one_pow,sub_self]

lemma tensorDifference_congr_right (A : Module.End F M)
    (B : Module.End F N) (C : Module.End F V) (e : N ≃ₗ[F] V)
    (he : e.toLinearMap.comp B = C.comp e.toLinearMap) :
    (TensorProduct.congr (LinearEquiv.refl F M) e).toLinearMap.comp (tensorDifference A B) =
      (tensorDifference A C).comp (TensorProduct.congr (LinearEquiv.refl F M) e).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  have hey := LinearMap.congr_fun he y
  change e (B y) = C (e y) at hey
  simp [tensorDifference, TensorProduct.map_tmul, map_sub, map_add, hey]

section Pi
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module F (P i)]

lemma tensorDifference_piRight (A : Module.End F M) (B : ∀ i, Module.End F (P i)) :
    (TensorProduct.piRight F F M P).toLinearMap.comp (tensorDifference A (LinearMap.piMap B)) =
      (LinearMap.piMap (fun i => tensorDifference A (B i))).comp
        (TensorProduct.piRight F F M P).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  funext i
  simp [tensorDifference, LinearMap.piMap, TensorProduct.piRight_apply,
    TensorProduct.map_tmul, map_sub]

lemma compressionDimension_tensor_piRight [FiniteDimensional F M]
    [∀ i, FiniteDimensional F (P i)]
    (a : ℕ) (A : Module.End F M) (B : ∀ i, Module.End F (P i))
    (hUK : ∀ i, LinearMap.range ((tensorDifference A (B i))^a) ≤
      LinearMap.ker ((tensorDifference A (B i))^(a+1))) :
    compressionDimension a (tensorDifference A (LinearMap.piMap B)) =
      ∑ i, compressionDimension a (tensorDifference A (B i)) := by
  rw [compressionDimension_similarity a (TensorProduct.piRight F F M P) _ _
    (tensorDifference_piRight A B), compressionDimension_piMap a _ hUK]

end Pi
/-- A uniform estimate on individual Jordan blocks extends to every finite
nilpotent operator. The displayed blockwise estimate is the only premise
still to be supplied by the scalar tensor calculation. -/
theorem tensor_lower_bound_of_blockwise [FiniteDimensional F N]
    (a : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hblock : ∀ s ≤ 2*a+1,
      (2*a+1) * min s (2*a+1-s) ≤
        4 * compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)))
    (T : Module.End F N) (hT : T^(2*a+1)=0) :
    (2*a+1) * compressionDimension a T ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) T) := by
  obtain ⟨d,sizes,hs,e,he⟩ := exists_jordan_decomposition T (2*a+1) hT
  have hUK (i : Fin d) :
      LinearMap.range ((tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1))^a) ≤
      LinearMap.ker ((tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1))^(a+1)) := by
    apply range_le_ker_of_nilpotent
    exact tensorDifference_pow (2*a+1) _ _ (shift_nilpotent F a _ (by omega))
      (shift_nilpotent F (sizes i) _ (hs i))
  have hdim : compressionDimension a (tensorDifference (shiftBy F a 1) T) =
      ∑ i, compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1)) := by
    rw [compressionDimension_similarity a
      (TensorProduct.congr (LinearEquiv.refl F (Fin a → F)) e) _ _
        (tensorDifference_congr_right (shiftBy F a 1) T _ e he)]
    exact compressionDimension_tensor_piRight a _ _ hUK
  rw [compressionDimension_of_jordan F a T sizes hs e he, hdim,
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hblock (sizes i) (hs i))

end AsymptoticSierksma
