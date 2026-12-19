/-
Derived from AlexKontorovich/PrimeNumberTheoremAnd, commit 2e6b8d28eafa94b4ef12bcc8e96283be74492dc7.
Upstream source: PrimeNumberTheoremAnd/ZetaConj.lean
Modified for the pinned Lean 4.35.0-rc2 certificate: blueprint metadata removed;
see source-manifest.json and extract.py for the exact compatibility changes.
Original attribution notices are preserved. License: Apache-2.0 (LICENSE.upstream).
-/
module


public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp


public section

open scoped Complex ComplexConjugate


/-
Now in Mathlib:
-/












theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp











theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj']

theorem logDerivZeta_conj (s : ℂ) :
    (deriv riemannZeta / riemannZeta) (conj s) = conj ((deriv riemannZeta / riemannZeta) s) := by
  simp [deriv_riemannZeta_conj, riemannZeta_conj]

theorem logDerivZeta_conj' (s : ℂ) :
    (logDeriv riemannZeta) (conj s) = conj (logDeriv riemannZeta s) := logDerivZeta_conj s

/-
% TODO: Submit this to Mathlib.
-/
set_option backward.isDefEq.respectTransparency false in











theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]
