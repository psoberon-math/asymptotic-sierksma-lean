module
public import AsymptoticSierksma.JordanBlock
public import Mathlib.RingTheory.AdjoinRoot
/-!
# Polynomial quotient blocks in Jordan coordinates

The PID decomposition supplies quotients of `F[X]` by the span of `X^s`.
The reversed power basis of `AdjoinRoot (X^s)` identifies each such quotient
with `Fin s → F`, with scalar multiplication by `X` exactly the descending
nilpotent shift. The construction also includes the zero-size block.
-/

@[expose] public section
open Polynomial Module
namespace AsymptoticSierksma
variable (F : Type*) [Field F]

noncomputable def polynomialBlockBasis (s : ℕ) :
    Basis (Fin s) F (AdjoinRoot ((X : F[X])^s)) :=
  ((AdjoinRoot.powerBasis' (monic_X_pow s)).basis.reindex
    (finCongr (by simp))).reindex (Fin.revPerm)

lemma polynomialBlockBasis_apply (s : ℕ) (i : Fin s) :
    polynomialBlockBasis F s i = AdjoinRoot.root ((X : F[X])^s) ^ (s-1-i.val) := by
  simp only [polynomialBlockBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp
  congr 1
  omega

lemma polynomialBlock_root_pow (s : ℕ) :
    AdjoinRoot.root ((X : F[X])^s)^s = 0 := by
  rw [←AdjoinRoot.mk_X, ←map_pow, AdjoinRoot.mk_self]

noncomputable def adjoinRootBlockEquiv (s : ℕ) :
    AdjoinRoot ((X : F[X])^s) ≃ₗ[F] (Fin s → F) :=
  (polynomialBlockBasis F s).equivFun

lemma adjoinRootBlockEquiv_basis (s : ℕ) (i j : Fin s) :
    adjoinRootBlockEquiv F s (polynomialBlockBasis F s i) j = if i=j then 1 else 0 :=
  Basis.equivFun_self _ _ _

lemma root_mul_polynomialBlockBasis (s : ℕ) (i : Fin s) :
    AdjoinRoot.root ((X : F[X])^s) * polynomialBlockBasis F s i =
      if h : i.val=0 then 0 else polynomialBlockBasis F s ⟨i.val-1,by omega⟩ := by
  rw [polynomialBlockBasis_apply]
  split_ifs with hi
  · rw [←pow_succ',show s-1-i.val+1=s by omega,polynomialBlock_root_pow]
  · rw [polynomialBlockBasis_apply, ←pow_succ']
    congr 1
    simp only [Fin.val_mk]
    omega

lemma adjoinRootBlockEquiv_mul_root (s : ℕ) (z : AdjoinRoot ((X:F[X])^s)) :
    adjoinRootBlockEquiv F s (AdjoinRoot.root ((X:F[X])^s) * z) =
      shiftBy F s 1 (adjoinRootBlockEquiv F s z) := by
  have heq : (adjoinRootBlockEquiv F s).toLinearMap.comp
      (LinearMap.mulLeft F (AdjoinRoot.root ((X:F[X])^s))) =
      (shiftBy F s 1).comp (adjoinRootBlockEquiv F s).toLinearMap := by
    apply (polynomialBlockBasis F s).ext
    intro i
    ext j
    change adjoinRootBlockEquiv F s
      (AdjoinRoot.root ((X:F[X])^s) * polynomialBlockBasis F s i) j =
      (shiftBy F s 1 (adjoinRootBlockEquiv F s (polynomialBlockBasis F s i))) j
    rw [root_mul_polynomialBlockBasis]
    by_cases hi : i.val=0
    · simp only [hi,dite_true,map_zero,Pi.zero_apply]
      simp only [shiftBy,LinearMap.coe_mk,AddHom.coe_mk]
      split_ifs with hj
      · rw [adjoinRootBlockEquiv_basis]
        rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
      · rfl
    · simp only [hi,dite_false]
      rw [adjoinRootBlockEquiv_basis]
      simp only [shiftBy,LinearMap.coe_mk,AddHom.coe_mk]
      by_cases hj : j.val+1<s
      · simp only [hj,dite_true]
        rw [adjoinRootBlockEquiv_basis]
        simp only [Fin.ext_iff,Fin.val_mk]
        have he : i.val-1=j.val ↔ i.val=j.val+1 := by omega
        simp only [he]
      · simp only [hj,dite_false,Fin.ext_iff,Fin.val_mk]
        rw [ite_eq_right (by omega)]
  exact LinearMap.congr_fun heq z


/-- The module quotient and the root-adjoining quotient have the same elements;
this equivalence keeps their scalar structures explicit. -/
def quotientAdjoinRootEquiv (s : ℕ) :
    (F[X] ⧸ (Ideal.span {(X:F[X])^s})) ≃ₗ[F] AdjoinRoot ((X:F[X])^s) where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma quotientAdjoinRootEquiv_X_smul (s : ℕ)
    (z : F[X] ⧸ (Ideal.span {(X:F[X])^s})) :
    quotientAdjoinRootEquiv F s ((X:F[X]) • z) =
      AdjoinRoot.root ((X:F[X])^s) * quotientAdjoinRootEquiv F s z := by
  induction z using Quotient.inductionOn with
  | h q =>
    change AdjoinRoot.mk ((X:F[X])^s) (X*q) = _
    rw [map_mul,AdjoinRoot.mk_X]
    rfl

/-- The actual polynomial module quotient in descending Jordan coordinates. -/
noncomputable def polynomialBlockEquiv (s : ℕ) :
    (F[X] ⧸ Submodule.span F[X] {(X:F[X])^s}) ≃ₗ[F] (Fin s → F) :=
  (((Submodule.quotEquivOfEq
    (Submodule.span F[X] {(X:F[X])^s}) (Ideal.span {(X:F[X])^s})
    Ideal.submodule_span_eq).restrictScalars F).trans
      (quotientAdjoinRootEquiv F s)).trans (adjoinRootBlockEquiv F s)

/-- Multiplication by `X` becomes the proved descending nilpotent shift. -/
theorem polynomialBlockEquiv_smul_X (s : ℕ)
    (z : F[X] ⧸ Submodule.span F[X] {(X:F[X])^s}) :
    polynomialBlockEquiv F s ((X:F[X]) • z) =
      shiftBy F s 1 (polynomialBlockEquiv F s z) := by
  unfold polynomialBlockEquiv
  simp only [LinearEquiv.trans_apply,LinearEquiv.restrictScalars_apply]
  rw [map_smul, quotientAdjoinRootEquiv_X_smul, adjoinRootBlockEquiv_mul_root]

end AsymptoticSierksma
