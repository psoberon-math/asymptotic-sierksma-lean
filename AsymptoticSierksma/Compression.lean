module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic

/-!
# Common compression of cyclic traces

The same two linear maps, chosen once from a kernel/image subquotient,
annihilate every trace error and send identity to identity.
-/

@[expose] public section

namespace AsymptoticSierksma

open Finset LinearMap
open Polynomial

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- Quotient of a subspace `K` by the part of `U` contained in it. -/
abbrev Subquotient (U K : Submodule F M) := K ⧸ U.comap K.subtype

/-- A single compression handles every map taking `K` into `U`.
The maps are chosen independently of the endomorphism to be compressed. -/
theorem exists_common_compression (U K : Submodule F M) (hUK : U ≤ K) :
    ∃ (ι : Subquotient U K →ₗ[F] M) (π : M →ₗ[F] Subquotient U K),
      π.comp ι = LinearMap.id ∧
      (∀ c, ι c ∈ K) ∧
      (∀ x ∈ U, π x = 0) ∧
      ∀ L : M →ₗ[F] M, (∀ x ∈ K, L x ∈ U) → π.comp (L.comp ι) = 0 := by
  let W := U.comap K.subtype
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  obtain ⟨π, hπ⟩ := W.mkQ.exists_extend
  refine ⟨K.subtype.comp s, π, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.comp_assoc, hπ, hs]
  · intro c
    exact (s c).property
  · intro x hx
    have h := LinearMap.congr_fun hπ ⟨x, hUK hx⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using
      h.trans ((Submodule.Quotient.mk_eq_zero W).2 hx)
  · intro L hL
    apply LinearMap.ext
    intro c
    have hx := hL (s c) (s c).property
    have h := LinearMap.congr_fun hπ ⟨L (s c), hUK hx⟩
    exact h.trans ((Submodule.Quotient.mk_eq_zero W).2 hx)

/-- The range in the manuscript is contained in its kernel. -/
theorem range_pow_le_ker_pow (T : M →ₗ[F] M) {p a : ℕ}
    (ha : a ≤ p) (hT : T ^ p = 0) :
    LinearMap.range (T ^ a) ≤ LinearMap.ker (T ^ (p - a)) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel ha, hT]
  rfl

/-- In prime characteristic the cyclic norm polynomial is a power of the difference.
This holds in a noncommutative ring as well. -/
theorem geom_sum_eq_sub_one_pow {R : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (r : R) :
    ∑ j ∈ Finset.range p, r ^ j = (r - 1) ^ (p - 1) := by
  let e : ℕ[X] →+* R := Polynomial.eval₂RingHom' (Nat.castRingHom R) (r - 1)
    (fun n => Nat.cast_commute n (r - 1))
  have he : e Polynomial.X = r - 1 := by simp [e]
  have hpoly := congrArg e
    (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℕ) p)
  simp only [Polynomial.sum_comp, Polynomial.X_pow_comp, map_sum,
    map_pow, map_add, map_one, he, sub_add_cancel, map_mul, map_natCast] at hpoly
  rw [hpoly]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [Nat.sub_add_cancel hp.one_le, Nat.choose_self, Nat.cast_one, one_mul]
  · intro j hj hjne
    have hdiv : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by
      have := Finset.mem_range.mp hj
      omega)
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, Nat.cast_mul, hp0, zero_mul, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.sub_lt hp.pos (by omega))))

/-- Sandwiching by fixed maps is a linear operation on endomorphisms. -/
def sandwich {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] (π : M →ₗ[F] Q) (ι : N →ₗ[F] M) :
    (M →ₗ[F] M) →ₗ[F] (N →ₗ[F] Q) where
  toFun L := π.comp (L.comp ι)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- A sufficiently high commutator difference vanishes between the two cutoffs. -/
theorem sandwich_commutator_pow_zero {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (T L : M →ₗ[F] M) {a b n : ℕ} (hab : a + b ≤ n + 1)
    (hπ : π.comp (T ^ a) = 0) (hι : ((-T) ^ b).comp ι = 0) :
    sandwich π ι (((LinearMap.mulLeft F T + LinearMap.mulRight F (-T)) ^ n) L) = 0 := by
  have hc := LinearMap.commute_mulLeft_right (R := F) T (-T)
  rw [hc.add_pow']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_nsmul]
  apply Finset.sum_eq_zero
  intro ij hij
  suffices h : sandwich π ι
      ((LinearMap.mulLeft F T ^ ij.1 * LinearMap.mulRight F (-T) ^ ij.2) L) = 0 by
    rw [h]
    simp
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  change π.comp (((T ^ ij.1) * (L * (-T) ^ ij.2)).comp ι) = 0
  have hij' := Finset.mem_antidiagonal.mp hij
  by_cases hi : a ≤ ij.1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk, pow_add]
    simp only [Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    rw [hπ]
    simp
  · have hj : b ≤ ij.2 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk, add_comm b k, pow_add]
    change π.comp ((T ^ ij.1 * (L * ((-T) ^ k * (-T) ^ b))).comp ι) = 0
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [hι]
    simp

/-- The cyclic conjugate sum, with the same inverse-first convention as Appendix A. -/
def cyclicTrace (p : ℕ) (τ : M ≃ₗ[F] M) (L : M →ₗ[F] M) : M →ₗ[F] M :=
  ∑ j ∈ Finset.range p,
    ((τ.symm : M →ₗ[F] M) ^ j) * L * ((τ : M →ₗ[F] M) ^ j)

/-- Every cyclic conjugate sum vanishes between the two difference cutoffs.
No basis, Jordan decomposition, finite-dimensionality or tensor presentation is used. -/
theorem sandwich_cyclicTrace_zero {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] {p a b : ℕ} [CharP F p]
    (hp : p.Prime) (hab : a + b ≤ p)
    (τ : M ≃ₗ[F] M) (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (hπ : π.comp (((τ : M →ₗ[F] M) - 1) ^ a) = 0)
    (hι : (((τ : M →ₗ[F] M) - 1) ^ b).comp ι = 0)
    (L : M →ₗ[F] M) : sandwich π ι (cyclicTrace p τ L) = 0 := by
  let v : M →ₗ[F] M := τ
  let u : M →ₗ[F] M := τ.symm
  let T := v - 1
  let C := LinearMap.mulLeft F u * LinearMap.mulRight F v
  let D := LinearMap.mulLeft F T + LinearMap.mulRight F (-T)
  let A := -LinearMap.mulLeft F u
  have huv : u * v = 1 := by ext x; exact τ.symm_apply_apply x
  have hvu : v * u = 1 := by ext x; exact τ.apply_symm_apply x
  have hTu : T * u = u * T := by
    dsimp [T]
    rw [sub_mul, mul_sub, huv, hvu, one_mul, mul_one]
  have hDA : Commute D A := by
    change D * A = A * D
    ext W x
    change (T * (-(u * W)) + (-(u * W)) * (-T)) x =
      (-(u * (T * W + W * (-T)))) x
    have h : T * (-(u * W)) + (-(u * W)) * (-T) =
        -(u * (T * W + W * (-T))) := by
      simp only [mul_neg, neg_mul, neg_neg, mul_add]
      rw [← mul_assoc T u, hTu]
      noncomm_ring
    exact congrArg (fun f : M →ₗ[F] M => f x) h
  have hC : C - 1 = D * A := by
    ext W x
    change (u * (W * v) - W) x =
      (T * (-(u * W)) + (-(u * W)) * (-T)) x
    have h : u * (W * v) - W = T * (-(u * W)) + (-(u * W)) * (-T) := by
      dsimp [T]
      simp only [sub_mul, mul_sub, mul_neg, neg_mul, one_mul, mul_one]
      rw [← mul_assoc v u, hvu, one_mul]
      noncomm_ring
    exact congrArg (fun f : M →ₗ[F] M => f x) h
  have hp0 : (p : Module.End F (Module.End F M)) = 0 := by
    ext W x
    change p • W x = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  have hnorm : cyclicTrace p τ L = ((C - 1) ^ (p - 1)) L := by
    rw [← geom_sum_eq_sub_one_pow hp hp0]
    simp only [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hc := LinearMap.commute_mulLeft_right (R := F) u v
    simp only [C, hc.mul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
      Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rfl
  have hminus : ((-T) ^ b).comp ι = 0 := by
    rw [show -T = (-1 : F) • T by simp, smul_pow, LinearMap.smul_comp]
    change (-1 : F) ^ b • ((((τ : M →ₗ[F] M) - 1) ^ b).comp ι) = 0
    rw [hι, smul_zero]
  rw [hnorm, hC, hDA.mul_pow, Module.End.mul_apply]
  exact sandwich_commutator_pow_zero π ι T ((A ^ (p - 1)) L)
    (by omega) hπ hminus

/-- A cyclic action of prime order has nilpotent first difference. -/
theorem cyclic_difference_pow_eq_zero {p : ℕ} [CharP F p] (hp : p.Prime)
    (τ : M ≃ₗ[F] M) (hτ : (τ : M →ₗ[F] M) ^ p = 1) :
    ((τ : M →ₗ[F] M) - 1) ^ p = 0 := by
  nontriviality M
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : Module.End F M) = 0 := by
    ext x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F M) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  rw [sub_pow_char_of_commute p (Commute.one_right _), hτ, one_pow, sub_self]

/-- The manuscript's kernel/image subquotient admits one common compression.
It preserves identity and kills every cyclic conjugate sum. The exponent `a`
is arbitrary, making the statement reusable independently of the polynomial module. -/
theorem exists_cyclic_compression {p a : ℕ} [CharP F p] (hp : p.Prime)
    (ha : a ≤ p) (τ : M ≃ₗ[F] M) (hτ : (τ : M →ₗ[F] M) ^ p = 1) :
    let T := (τ : M →ₗ[F] M) - 1
    let C := Subquotient (LinearMap.range (T ^ a)) (LinearMap.ker (T ^ (p - a)))
    ∃ (ι : C →ₗ[F] M) (π : M →ₗ[F] C),
      π.comp ι = LinearMap.id ∧
      ∀ L : M →ₗ[F] M, π.comp ((cyclicTrace p τ L).comp ι) = 0 := by
  dsimp only
  let T := (τ : M →ₗ[F] M) - 1
  let U := LinearMap.range (T ^ a)
  let K := LinearMap.ker (T ^ (p - a))
  have hUK : U ≤ K := range_pow_le_ker_pow T ha (cyclic_difference_pow_eq_zero hp τ hτ)
  obtain ⟨ι, π, hπι, hιK, hπU, _⟩ := exists_common_compression U K hUK
  refine ⟨ι, π, hπι, ?_⟩
  intro L
  apply sandwich_cyclicTrace_zero (a := a) (b := p - a) hp (Nat.add_sub_of_le ha).le τ π ι
  · ext x
    exact hπU ((T ^ a) x) ⟨x, rfl⟩
  · apply LinearMap.ext
    intro x
    exact hιK x

end AsymptoticSierksma



