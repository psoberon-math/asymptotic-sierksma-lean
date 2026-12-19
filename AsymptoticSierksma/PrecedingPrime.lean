module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! An elementary bridge from a quantitative prime number theorem for the
actual Chebyshev `psi` function to a preceding prime with logarithmic gap.

This module proves the implication on the certificate's existing Mathlib pin.
It does not supply or assume as an axiom the quantitative prime number theorem:
that analytic estimate remains an explicit hypothesis of the final theorem.
The resulting prime is odd and the gap constant is exactly `1`.
-/

@[expose] public section
noncomputable section
open Asymptotics Filter Real
open scoped BigOperators Topology

namespace AsymptoticSierksma

 theorem medium_decay_littleO (c : ℝ) (hc : 0<c) :
    (fun x : ℝ=>Real.exp (-c*(Real.log x)^((1:ℝ)/10))) =o[atTop]
      (fun x=>1/(Real.log x)^2) := by
  have ht : Tendsto (fun x : ℝ=>(Real.log x)^((1:ℝ)/10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp Real.tendsto_log_atTop
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (-20)).comp_tendsto ht
  refine h.congr' (Filter.Eventually.of_forall (fun _=>rfl)) ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_def]
  rw [←Real.rpow_mul (le_of_lt hx)]
  norm_num

theorem sqrt_littleO_div_log_sq :
    Real.sqrt =o[atTop] (fun x : ℝ=>x/(Real.log x)^2) := by
  have hn : ∀ᶠx : ℝ in atTop,(Real.log x)^2≠0 :=
    (Real.tendsto_log_atTop.eventually_gt_atTop 0).mono (fun x hx=>pow_ne_zero _ hx.ne')
  apply (isLittleO_mul_iff_isLittleO_div hn).mp
  have hlog : (fun x : ℝ=>(Real.log x)^2) =o[atTop] (fun x=>x^((1:ℝ)/2)) := by
    simpa only [Real.rpow_two] using isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)
  have h := hlog.mul_isBigO (isBigO_refl Real.sqrt atTop)
  refine h.congr' (Filter.Eventually.of_forall (fun _=>rfl)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.sqrt_eq_rpow,←Real.rpow_add hx]
  norm_num

theorem theta_medium_littleO (c : ℝ) (hc : 0<c)
    (hpsi : (Chebyshev.psi-id) =O[atTop]
      (fun x : ℝ=>x*Real.exp (-c*(Real.log x)^((1:ℝ)/10)))) :
    (Chebyshev.theta-id) =o[atTop] (fun x : ℝ=>x/(Real.log x)^2) := by
  have hm := (isBigO_refl (fun x : ℝ=>x) atTop).mul_isLittleO (medium_decay_littleO c hc)
  have hp : (Chebyshev.psi-id) =o[atTop] (fun x : ℝ=>x/(Real.log x)^2) :=
    hpsi.trans_isLittleO (by simpa only [mul_one_div] using hm)
  have hpt : (Chebyshev.psi-Chebyshev.theta) =o[atTop]
      (fun x : ℝ=>x/(Real.log x)^2) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_littleO_div_log_sq
  convert hp.sub hpt using 1
  ext x
  simp only [Pi.sub_apply,id_eq]
  ring

theorem theta_medium_eventual_log_sq (c : ℝ) (hc : 0<c)
    (hpsi : (Chebyshev.psi-id) =O[atTop]
      (fun x : ℝ=>x*Real.exp (-c*(Real.log x)^((1:ℝ)/10)))) :
    ∀ᶠx : ℝ in atTop, |Chebyshev.theta x-x|≤x/(Real.log x)^2 := by
  have h := (theta_medium_littleO c hc hpsi).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
  simpa only [Pi.sub_apply,id_eq,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (div_nonneg hx0.le (sq_nonneg _))] using hx

theorem theta_medium_eventual_eighth_log (c : ℝ) (hc : 0<c)
    (hpsi : (Chebyshev.psi-id) =O[atTop]
      (fun x : ℝ=>x*Real.exp (-c*(Real.log x)^((1:ℝ)/10)))) :
    ∀ᶠx : ℝ in atTop, |Chebyshev.theta x-x|≤x/(8*Real.log x) := by
  filter_upwards [theta_medium_eventual_log_sq c hc hpsi,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,eventually_gt_atTop (0:ℝ)] with x hx hlog hx0
  apply hx.trans
  apply div_le_div_of_nonneg_left hx0.le (by positivity)
  nlinarith


/-- A positive increment of the actual Chebyshev sum supplies an actual prime. -/
theorem exists_prime_of_theta_lt (r : ℕ) (y : ℝ)
    (hθ : Chebyshev.theta y < Chebyshev.theta (r:ℝ)) :
    ∃p:ℕ,p.Prime ∧ y<(p:ℝ) ∧ p≤r := by
  classical
  have hnot : ¬Nat.primesLE r ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro hsub
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _=>Real.log_natCast_nonneg p)
    rw [←Chebyshev.theta_eq_sum_primesLE_log r,←Chebyshev.theta_eq_sum_primesLE y] at hle
    exact (not_le_of_gt hθ) hle
  obtain ⟨p,hpr,hpy⟩ := Finset.not_subset.mp hnot
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hpr
  refine ⟨p,hp,?_,hle⟩
  apply lt_of_not_ge
  intro h
  exact hpy (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hp⟩)

/-- The elementary numerical comparison used at the two endpoints. -/
theorem theta_increment_of_errors {x y:ℝ} (hx:0<x) (hl:0<Real.log x)
    (hy:y=x-x/Real.log x) (hyx:y≤x) (hlog:Real.log x/2≤Real.log y)
    (hex:|Chebyshev.theta x-x|≤x/(8*Real.log x))
    (hey:|Chebyshev.theta y-y|≤y/(8*Real.log y)) :
    Chebyshev.theta y<Chebyshev.theta x := by
  have hly : 0<Real.log y := lt_of_lt_of_le (half_pos hl) hlog
  have he : y/(8*Real.log y)≤x/(4*Real.log x) := by
    calc
      _ ≤ x/(8*Real.log y) := div_le_div_of_nonneg_right hyx (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
  have h1 := (abs_le.mp hex).1
  have h2 := (abs_le.mp hey).2
  have hd : 0<x/Real.log x := div_pos hx hl
  have e1 : x/(8*Real.log x)=(x/Real.log x)/8 := by ring
  have e2 : x/(4*Real.log x)=(x/Real.log x)/4 := by ring
  rw [e1] at h1
  rw [e2] at he
  linarith

/-- An eventually logarithmically small theta error gives the exact
preceding-prime hypothesis, with uniform gap constant C=1. -/
theorem preceding_prime_of_eventual_theta_error
    (herror : ∀ᶠx:ℝ in atTop,|Chebyshev.theta x-x|≤x/(8*Real.log x)) :
    ∃R:ℕ,∀r:ℕ,R≤r→∃p:ℕ,p.Prime ∧ 2<p ∧ p≤r ∧
      ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤(r:ℝ) := by
  obtain ⟨M,hM⟩ := (eventually_atTop.1 herror)
  obtain ⟨R,hR⟩ := exists_nat_gt (max (8:ℝ) (max (2*M) (Real.exp 2)))
  refine ⟨R,?_⟩
  intro r hr
  have hrr : (R:ℝ)≤r := by exact_mod_cast hr
  have hlarge : max (8:ℝ) (max (2*M) (Real.exp 2))<(r:ℝ) := hR.trans_le hrr
  have hr8 : (8:ℝ)<r := (le_max_left _ _).trans_lt hlarge
  have hrM : 2*M≤(r:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge.le)
  have hre : Real.exp 2≤(r:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge.le)
  have hl2 : 2≤Real.log (r:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hre
  have hl : 0<Real.log (r:ℝ) := by linarith
  let y : ℝ := (r:ℝ)-(r:ℝ)/Real.log (r:ℝ)
  have hhalf : (r:ℝ)/2≤y := by
    have hd : (r:ℝ)/Real.log (r:ℝ)≤(r:ℝ)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2
    dsimp [y]
    linarith
  have hyM : M≤y := by linarith
  have hrM' : M≤(r:ℝ) := by linarith
  have hyx : y≤(r:ℝ) := by
    dsimp [y]
    exact sub_le_self _ (div_nonneg (by positivity) hl.le)
  have hlog2 : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
    linarith
  have hlog : Real.log (r:ℝ)/2≤Real.log y := by
    have h := Real.log_le_log (by positivity:(0:ℝ)<(r:ℝ)/2) hhalf
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  have hθ := theta_increment_of_errors (by positivity:(0:ℝ)<r) hl rfl hyx hlog
    (hM r hrM') (hM y hyM)
  obtain ⟨p,hp,hyp,hpr⟩ := exists_prime_of_theta_lt r y hθ
  refine ⟨p,hp,?_,hpr,?_⟩
  · have hp2 : (2:ℝ)<p := by linarith
    exact_mod_cast hp2
  · have hg : (r:ℝ)-(p:ℝ)<(r:ℝ)/Real.log (r:ℝ) := by dsimp [y] at hyp;linarith
    have hh := mul_lt_mul_of_pos_right hg hl
    rw [div_mul_cancel₀ _ hl.ne'] at hh
    simpa only [Nat.cast_sub hpr] using hh.le

/-- A standard eventual `x / log² x` error estimate is more than sufficient. -/
theorem preceding_prime_of_eventual_theta_log_sq_error (B : ℝ)
    (herror : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ B * x / (Real.log x)^2) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ p : ℕ,
      p.Prime ∧ 2 < p ∧ p ≤ r ∧
      ((r-p:ℕ):ℝ) * Real.log (r:ℝ) ≤ (r:ℝ) := by
  apply preceding_prime_of_eventual_theta_error
  filter_upwards [herror, eventually_ge_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (8*B)))]
    with x hx hx0 hxlog
  have hl : 0 < Real.log x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hxlog)
  have hB : 8*B ≤ Real.log x := (le_max_right _ _).trans hxlog
  apply hx.trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hl) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right hB (mul_nonneg hx0 hl.le)
  nlinarith

/-- A quantitative prime number theorem in the standard `MediumPNT` form
implies the exact preceding-prime estimate needed by the affine asymptotic
counting theorem. No quantitative prime-location result is hidden in this
statement: the sole analytic input is the displayed estimate for `psi`. -/
theorem preceding_prime_of_mediumPNT
    (hPNT : ∃ c : ℝ, 0 < c ∧
      (Chebyshev.psi - id) =O[atTop]
        (fun x : ℝ => x * Real.exp (-c * (Real.log x)^((1:ℝ)/10)))) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ p : ℕ,
      p.Prime ∧ 2 < p ∧ p ≤ r ∧
      ((r-p:ℕ):ℝ) * Real.log (r:ℝ) ≤ (r:ℝ) := by
  obtain ⟨c, hc, hpsi⟩ := hPNT
  exact preceding_prime_of_eventual_theta_error
    (theta_medium_eventual_eighth_log c hc hpsi)

end AsymptoticSierksma
