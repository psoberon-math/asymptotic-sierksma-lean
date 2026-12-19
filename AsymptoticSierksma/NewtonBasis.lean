module
public import AsymptoticSierksma.Pairing
public import AsymptoticSierksma.JordanBlock
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Data.Nat.Prime.Factorial
/-!
# Translation is one Jordan block

The normalized falling-factorial basis identifies translation minus identity
on coefficient arrays of length `n ≤ p` with the explicit descending shift.
This verifies the single-factor representation used in Appendix A.
-/

@[expose] public section
noncomputable section
open Polynomial Module
namespace AsymptoticSierksma

variable (F : Type*) [Field F] [DecidableEq F]

def descendingSequence : Polynomial.Sequence F where
  elems' := descPochhammer F
  degree_eq' n := by
    rw [degree_eq_natDegree (monic_descPochhammer F n).ne_zero, descPochhammer_natDegree]

lemma descCoeff_independent (n : ℕ) :
    LinearIndependent F (fun i : Fin n => Polynomial.toFn n (descPochhammer F i.val)) := by
  apply LinearIndependent.of_comp (Polynomial.ofFn n)
  have hpoly (i : Fin n) : Polynomial.ofFn n (Polynomial.toFn n (descPochhammer F i.val)) =
      descPochhammer F i.val := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simp
  convert (descendingSequence F).linearIndependent.comp Fin.val Fin.val_injective using 1
  funext i
  exact hpoly i

def descendingBasis (n : ℕ) : Basis (Fin n) F (Fin n → F) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (descCoeff_independent F n) (by simp)

@[simp] lemma descendingBasis_apply (n : ℕ) (i : Fin n) :
    descendingBasis F n i = Polynomial.toFn n (descPochhammer F i.val) := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

omit [DecidableEq F] in
lemma taylor_one_desc_succ (n : ℕ) :
    Polynomial.taylor (1 : F) (descPochhammer F (n+1)) =
      (X+1) * descPochhammer F n := by
  rw [Polynomial.taylor_apply, descPochhammer_succ_left, mul_comp, X_comp,
    comp_assoc, sub_comp, X_comp, one_comp]
  simp

omit [DecidableEq F] in
lemma desc_difference (n : ℕ) :
    Polynomial.taylor (1 : F) (descPochhammer F (n+1)) - descPochhammer F (n+1) =
      (n+1 : F) • descPochhammer F n := by
  rw [taylor_one_desc_succ, descPochhammer_succ_right]
  simp only [smul_eq_C_mul, map_add, map_natCast, map_one]
  ring

lemma zmod_factorial_ne_zero (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  omega

def newtonBasis (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    Basis (Fin n) (ZMod p) (Fin n → ZMod p) :=
  (descendingBasis (ZMod p) n).isUnitSMul (w := fun i : Fin n => (i.val.factorial : ZMod p)⁻¹)
    (fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (zmod_factorial_ne_zero p i.val (i.isLt.trans_le hn))))

@[simp] lemma newtonBasis_apply (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (i : Fin n) :
    newtonBasis p n hn i =
      (i.val.factorial : ZMod p)⁻¹ • Polynomial.toFn n (descPochhammer (ZMod p) i.val) := by
  rw [newtonBasis, Basis.isUnitSMul_apply, descendingBasis_apply]

lemma newtonBasis_difference_zero (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (hpos : 0<n) :
    (shiftCoeffs n (1 : ZMod p) - 1) (newtonBasis p n hn ⟨0,hpos⟩) = 0 := by
  apply Polynomial.injective_ofFn n
  have h1 : Polynomial.ofFn n (Polynomial.toFn n (1 : (ZMod p)[X])) = 1 := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using hpos
  simp [newtonBasis_apply, map_sub, ofFn_shiftCoeffs, h1]

lemma newtonBasis_difference_succ (p n j : ℕ) [Fact p.Prime] (hn : n ≤ p) (hj : j+1<n) :
    (shiftCoeffs n (1 : ZMod p) - 1) (newtonBasis p n hn ⟨j+1,hj⟩) =
      newtonBasis p n hn ⟨j,by omega⟩ := by
  apply Polynomial.injective_ofFn n
  have hj0 : j<n := by omega
  have hb (k : ℕ) (hk : k<n) :
      Polynomial.ofFn n (Polynomial.toFn n (descPochhammer (ZMod p) k)) =
      descPochhammer (ZMod p) k := by
    apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using hk
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, newtonBasis_apply,
    map_smul, ofFn_shiftCoeffs, hb (j+1) hj, hb j hj0]
  rw [desc_difference]
  rw [smul_smul]
  congr 1
  have hn0 := zmod_factorial_ne_zero p j (hj0.trans_le hn)
  have hn1 : (j+1 : ZMod p) ≠ 0 := by
    have h : ((j+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (hj.trans_le hn)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hn0, hn1]

/-- In normalized falling-factorial coordinates, translation minus identity is
exactly the descending size-`n` nilpotent Jordan shift. -/
theorem shiftCoeffs_jordan (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) :
    (newtonBasis p n hn).equivFun.toLinearMap.comp (shiftCoeffs n (1 : ZMod p) - 1) =
      (shiftBy (ZMod p) n 1).comp (newtonBasis p n hn).equivFun.toLinearMap := by
  apply (newtonBasis p n hn).ext
  intro i
  rcases i with ⟨i,hi⟩
  cases i with
  | zero =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      newtonBasis_difference_zero p n hn hi, map_zero]
    funext j
    dsimp [shiftBy]
    split_ifs with hj
    · rw [Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> simp_all
    · rfl
  | succ i =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      newtonBasis_difference_succ p n i hn hi]
    funext j
    dsimp [shiftBy]
    split_ifs with hj
    · rw [Basis.repr_self_apply, Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      simp only [Nat.add_right_cancel_iff]
    · rw [Basis.repr_self_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> simp_all

end AsymptoticSierksma
