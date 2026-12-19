module
public import AsymptoticSierksma.BlockDecomposition
public import AsymptoticSierksma.PolynomialJordanBlock
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.AdjoinRoot
/-!
# Existence of finite nilpotent Jordan decompositions

The existing PID primary-decomposition theorem is applied to the polynomial
module defined by the nilpotent endomorphism. Each polynomial quotient is
then identified with the explicit descending Jordan shift.
-/

@[expose] public section
noncomputable section
open Polynomial Module LinearMap
open scoped DirectSum
namespace AsymptoticSierksma
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma exists_polynomial_primary_decomposition (T : Module.End F V) (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ),
      Nonempty ((Module.AEval' T) ≃ₗ[F[X]]
        (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) := by
  classical
  have htor : Module.IsTorsion' (Module.AEval' T) (Submonoid.powers (X : F[X])) := by
    rw [Submodule.isTorsion'_powers_iff]
    intro x
    refine ⟨p, ?_⟩
    obtain ⟨v,rfl⟩ := (Module.AEval'.of T).surjective x
    rw [Module.AEval'.X_pow_smul_of, hp]
    simp
  obtain ⟨d,sizes,⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition
    (Polynomial.irreducible_X (R := F)) htor
  exact ⟨d,sizes,⟨e.trans (DFinsupp.linearEquivFunOnFintype (R := F[X]))⟩⟩

omit [FiniteDimensional F V] in
lemma polynomial_primary_sizes_le (T : Module.End F V) (p : ℕ) (hp : T^p=0)
    (d : ℕ) (sizes : Fin d → ℕ)
    (e : (Module.AEval' T) ≃ₗ[F[X]]
      (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) :
    ∀ i, sizes i ≤ p := by
  classical
  have hX (x : Module.AEval' T) : (X : F[X])^p • x = 0 := by
    obtain ⟨v,rfl⟩ := (Module.AEval'.of T).surjective x
    rw [Module.AEval'.X_pow_smul_of, hp]
    simp
  intro i
  let y : ∀ j : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes j)} :=
    Pi.single i (Submodule.Quotient.mk (1 : F[X]))
  obtain ⟨x,hx⟩ := e.surjective y
  have hy : (X : F[X])^p • y = 0 := by
    rw [←hx, ←e.map_smul, hX, map_zero]
  have hyi := congrFun hy i
  change (X : F[X])^p • y i = 0 at hyi
  dsimp [y] at hyi
  simp only [Pi.single_eq_same] at hyi
  change (Submodule.Quotient.mk ((X : F[X])^p • (1 : F[X])) :
    F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)}) = 0 at hyi
  rw [smul_eq_mul,mul_one,Submodule.Quotient.mk_eq_zero] at hyi
  rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hyi
  have hd := Polynomial.natDegree_le_of_dvd hyi (pow_ne_zero p (X_ne_zero (R := F)))
  simpa using hd

/-- Every bounded nilpotent operator has a finite primary decomposition with
all cyclic lengths bounded by the nilpotence exponent. -/
theorem exists_bounded_polynomial_primary_decomposition (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      Nonempty ((Module.AEval' T) ≃ₗ[F[X]]
        (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) := by
  obtain ⟨d,sizes,⟨e⟩⟩ := exists_polynomial_primary_decomposition T p hp
  exact ⟨d,sizes,polynomial_primary_sizes_le T p hp d sizes e,⟨e⟩⟩

/-- The primary decomposition as an ordinary linear equivalence, exposing
intertwining with scalar multiplication by `X` in each quotient. -/
theorem exists_bounded_primary_intertwiner (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      ∃ e : V ≃ₗ[F] (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)}),
        ∀ x, e (T x) = (X : F[X]) • e x := by
  obtain ⟨d,sizes,hs,⟨e⟩⟩ := exists_bounded_polynomial_primary_decomposition T p hp
  refine ⟨d,sizes,hs,(Module.AEval'.of T).trans (e.restrictScalars F), ?_⟩
  intro x
  change e (Module.AEval'.of T (T x)) = (X : F[X]) • e (Module.AEval'.of T x)
  rw [←Module.AEval'.X_smul_of, e.map_smul]

/-- Every finite-dimensional bounded nilpotent operator is similar to a finite
product of explicit nilpotent shifts, all of size at most the bound. -/
theorem exists_jordan_decomposition (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      ∃ e : V ≃ₗ[F] (∀ i : Fin d, Fin (sizes i) → F),
        e.toLinearMap.comp T =
          (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap := by
  obtain ⟨d,sizes,hs,e,he⟩ := exists_bounded_primary_intertwiner T p hp
  let f := LinearEquiv.piCongrRight (fun i => polynomialBlockEquiv F (sizes i))
  refine ⟨d,sizes,hs,e.trans f, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change polynomialBlockEquiv F (sizes i) (e (T x) i) =
    (shiftBy F (sizes i) 1) (polynomialBlockEquiv F (sizes i) (e x i))
  rw [he]
  exact polynomialBlockEquiv_smul_X F (sizes i) (e x i)

end AsymptoticSierksma
