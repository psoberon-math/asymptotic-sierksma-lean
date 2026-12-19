module

public import AsymptoticSierksma.Definitions
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace AsymptoticSierksma

/-- The coefficient-vector evaluator is ordinary univariate polynomial evaluation. -/
theorem eval_ofFn_sum {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (v : Fin n → K) (x : K) :
    (Polynomial.ofFn n v).eval x = ∑ i : Fin n, v i * x ^ i.val := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Coefficient vectors of degree below the field size are determined by evaluations. -/
theorem coeffs_eq_zero_of_eval_eq_zero (p n : ℕ) [Fact p.Prime]
    (hn : n ≤ p) (v : Fin n → ZMod p)
    (hv : ∀ x : ZMod p, ∑ i : Fin n, v i * x ^ i.val = 0) : v = 0 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    ext i
    exact Fin.elim0 i
  have hp : Polynomial.ofFn n v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (Polynomial.ofFn n v) Function.injective_id
    · intro x
      simpa [eval_ofFn_sum] using hv x
    · simpa using (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hn0) v).trans_le hn
  apply Polynomial.injective_ofFn n
  simpa using hp

/-- Bivariate bounded-degree polynomials are determined by their values on the grid. -/
theorem evalBox_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun P : PolyBox p => evalBox p P) := by
  classical
  intro P Q hPQ
  have ha : (p - 1) / 2 ≤ p := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hcoeff (y : ZMod p) :
      (fun i : Fin ((p - 1) / 2) =>
        ∑ j : Fin ((p - 1) / 2), (P (i,j) - Q (i,j)) * y ^ j.val) = 0 := by
    apply coeffs_eq_zero_of_eval_eq_zero p _ ha
    intro x
    have hxy := congrFun (congrFun hPQ x) y
    simp only [evalBox] at hxy
    calc
      _ = evalBox p P x y - evalBox p Q x y := by
        simp only [evalBox, Finset.sum_mul, Finset.sum_sub_distrib, sub_mul]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
        all_goals apply Finset.sum_congr rfl; intro j hj; ring
      _ = 0 := sub_eq_zero.mpr hxy
  ext ij
  obtain ⟨i,j⟩ := ij
  have hrow : (fun j : Fin ((p - 1) / 2) => P (i,j) - Q (i,j)) = 0 := by
    apply coeffs_eq_zero_of_eval_eq_zero p _ ha
    intro y
    exact congrFun (hcoeff y) i
  exact sub_eq_zero.mp (congrFun hrow j)

@[simp] theorem evalBox_zero (p : ℕ) (x y : ZMod p) :
    evalBox p 0 x y = 0 := by simp [evalBox]

@[simp] theorem evalBox_add (p : ℕ) (P Q : PolyBox p) (x y : ZMod p) :
    evalBox p (P + Q) x y = evalBox p P x y + evalBox p Q x y := by
  simp [evalBox, add_mul, Finset.sum_add_distrib]

@[simp] theorem evalBox_smul (p : ℕ) (c : ZMod p) (P : PolyBox p) (x y : ZMod p) :
    evalBox p (c • P) x y = c * evalBox p P x y := by
  simp [evalBox, Finset.mul_sum, mul_assoc]

/-- Translation of an ordinary coefficient vector, implemented using polynomial Taylor expansion. -/
def shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  (Polynomial.toFn n).comp ((Polynomial.taylor c).comp (Polynomial.ofFn n))

@[simp] theorem ofFn_shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K)
    (v : Fin n → K) :
    Polynomial.ofFn n (shiftCoeffs n c v) = Polynomial.taylor c (Polynomial.ofFn n v) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [shiftCoeffs]
  · apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hn) v

@[simp] theorem eval_shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K)
    (v : Fin n → K) (x : K) :
    (∑ i : Fin n, shiftCoeffs n c v i * x ^ i.val) =
      ∑ i : Fin n, v i * (x + c) ^ i.val := by
  rw [← eval_ofFn_sum, ofFn_shiftCoeffs, Polynomial.taylor_eval, eval_ofFn_sum]

/-- Translate both variables by the same field element. -/
def translateBox (p : ℕ) [Fact p.Prime] (c : ZMod p) (P : PolyBox p) : PolyBox p :=
  fun ij => shiftCoeffs ((p - 1) / 2) c
    (fun i => shiftCoeffs ((p - 1) / 2) c (fun j => P (i,j)) ij.2) ij.1

/-- Translation of coefficients has the expected evaluation. -/
theorem eval_translateBox (p : ℕ) [Fact p.Prime] (c : ZMod p) (P : PolyBox p) (x y : ZMod p) :
    evalBox p (translateBox p c P) x y = evalBox p P (x+c) (y+c) := by
  classical
  simp only [evalBox, translateBox]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, eval_shiftCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin ((p - 1) / 2), (x+c)^i.val *
      (∑ j : Fin ((p - 1) / 2),
        shiftCoeffs ((p-1)/2) c (fun j => P (i,j)) j * y^j.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp_rw [eval_shiftCoeffs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A nonzero invariant subspace of a nilpotent map contains a nonzero kernel vector. -/
theorem exists_nonzero_mem_ker_of_nilpotent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (S : Submodule K M)
    (hS : ∀ x ∈ S, T x ∈ S)
    (n : ℕ) (v : M) (hv : v ∈ S) (hv0 : v ≠ 0) (hn : (T^n) v = 0) :
    ∃ w : M, w ∈ S ∧ w ≠ 0 ∧ T w = 0 := by
  induction n generalizing v with
  | zero => simpa using hv0 hn
  | succ n ih =>
    by_cases hTv : T v = 0
    · exact ⟨v, hv, hv0, hTv⟩
    · apply ih (T v) (hS v hv) hTv
      simpa [pow_succ, Module.End.mul_apply] using hn

end AsymptoticSierksma
