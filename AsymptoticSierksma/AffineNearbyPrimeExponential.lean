module
public import AsymptoticSierksma.AffineNearbyPrime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Conditional exponential loss from a quantitative nearby-prime estimate.
The prime-distribution input is the displayed numerical inequality; this
module neither asserts nor axiomatizes any theorem locating primes. -/

@[expose] public section
namespace AsymptoticSierksma

/-- The explicit loss constant supplied by the finite disk estimate. -/
noncomputable def affineNearbyPrimeLoss (d : ℕ) (C : ℝ) : ℝ :=
  (3*(d:ℝ)+4)*Real.log 2+(d:ℝ)*C

/-- The finite arithmetic factor is exponentially bounded whenever the
omitted number of colors times log r is at most C r. -/
theorem affine_nearbyPrime_factor_le_exp {p r d : ℕ} (hp : 0<p) (hpr : p≤r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ)) :
    (4:ℝ)^((p-1)*(d+1)) * 2^(r+(r-1)*(d+1)) * (r:ℝ)^((r-p)*d) ≤
      Real.exp (affineNearbyPrimeLoss d C*(r:ℝ)) := by
  have hr : (0:ℝ)<r := by exact_mod_cast hp.trans_le hpr
  have hlog2 : 0≤Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have hm : (p-1)*(d+1)≤r*(d+1) := Nat.mul_le_mul_right _ ((Nat.sub_le p 1).trans hpr)
  have hn : r+(r-1)*(d+1)≤r*(d+2) := by
    have h := Nat.mul_le_mul_right (d+1) (Nat.sub_le r 1)
    nlinarith
  have hm' : (((p-1)*(d+1):ℕ):ℝ)≤(r:ℝ)*((d:ℝ)+1) := by exact_mod_cast hm
  have hn' : ((r+(r-1)*(d+1):ℕ):ℝ)≤(r:ℝ)*((d:ℝ)+2) := by exact_mod_cast hn
  have hg := mul_le_mul_of_nonneg_left hgap (show (0:ℝ)≤d by positivity)
  have he : (((p-1)*(d+1):ℕ):ℝ)*Real.log 4+
      ((r+(r-1)*(d+1):ℕ):ℝ)*Real.log 2+
      (((r-p)*d:ℕ):ℝ)*Real.log (r:ℝ)≤affineNearbyPrimeLoss d C*(r:ℝ) := by
    rw [hlog4,Nat.cast_mul]
    have hm2 := mul_le_mul_of_nonneg_right hm' hlog2
    have hn2 := mul_le_mul_of_nonneg_right hn' hlog2
    dsimp [affineNearbyPrimeLoss]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hm2 hn2 hg ⊢
    nlinarith
  calc
    _ = Real.exp (((((p-1)*(d+1):ℕ):ℝ)*Real.log 4+
        ((r+(r-1)*(d+1):ℕ):ℝ)*Real.log 2)+
        (((r-p)*d:ℕ):ℝ)*Real.log (r:ℝ)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul]
      rw [Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log hr]
    _ ≤ _ := Real.exp_le_exp.mpr he

/-- Conditional asymptotic consequence, with an explicit dimension-dependent
constant and no hidden nearby-prime hypothesis. T may be any natural count. -/
theorem affine_exponential_of_finite_bound {p r d T : ℕ} (hp : 0<p) (hpr : p≤r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ))
    (hfinite : (r-1).factorial^d ≤ 4^((p-1)*(d+1)) *
      2^(r+(r-1)*(d+1)) * r^((r-p)*d) * T) :
    ((r-1).factorial:ℝ)^d≤Real.exp (affineNearbyPrimeLoss d C*(r:ℝ))*(T:ℝ) := by
  have hcast : ((r-1).factorial:ℝ)^d≤(4:ℝ)^((p-1)*(d+1)) *
      2^(r+(r-1)*(d+1)) * (r:ℝ)^((r-p)*d) * (T:ℝ) := by exact_mod_cast hfinite
  exact hcast.trans (mul_le_mul_of_nonneg_right
    (affine_nearbyPrime_factor_le_exp hp hpr C hgap) (by positivity))

/-- The displayed finite affine disk inequality implies the factorial lower
bound with exp(C_d r) loss under the explicit gap estimate. The primality of
p, when needed, belongs to the separate theorem producing hgeom. -/
theorem affine_exponential_of_disk_inequality {p r d T : ℕ} (hp : 0<p) (hpr : p≤r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    ((r-1).factorial:ℝ)^d≤Real.exp (affineNearbyPrimeLoss d C*(r:ℝ))*(T:ℝ) :=
  affine_exponential_of_finite_bound hp hpr C hgap
    (affine_factorial_of_disk_inequality hp hpr hgeom)

/-- Equivalent lower-bound form, with the factorial and exponential loss on
the same side. -/
theorem affine_lower_bound_of_disk_inequality {p r d T : ℕ} (hp : 0<p) (hpr : p≤r)
    (C : ℝ) (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    Real.exp (-(affineNearbyPrimeLoss d C*(r:ℝ)))*((r-1).factorial:ℝ)^d≤(T:ℝ) := by
  have h := affine_exponential_of_disk_inequality hp hpr C hgap hgeom
  rw [Real.exp_neg,←div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_comm] using h

/-- Finitely many positive small counts can be absorbed into an explicit
larger loss constant. This is purely arithmetic: positivity at the exceptional
values is an explicit premise, not an unproved Tverberg existence assertion. -/
theorem affine_exponential_finite_cutoff {d R : ℕ} (T : ℕ→ℕ) (C : ℝ)
    (hlarge : ∀r:ℕ,R≤r → 0<r →
      ((r-1).factorial:ℝ)^d≤Real.exp (C*(r:ℝ))*(T r:ℝ))
    (hsmall : ∀r:ℕ,0<r → r<R → 0<T r) :
    let C' := max 0 C+Real.log (((R-1).factorial:ℝ)^d)
    0≤C' ∧ ∀r:ℕ,0<r → ((r-1).factorial:ℝ)^d≤Real.exp (C'*(r:ℝ))*(T r:ℝ) := by
  let B : ℝ := ((R-1).factorial:ℝ)^d
  have hB : 1≤B := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (R-1))
  have hBpos : 0<B := zero_lt_one.trans_le hB
  have hlog : 0≤Real.log B := Real.log_nonneg hB
  let C' := max 0 C+Real.log B
  have hC' : 0≤C' := add_nonneg (le_max_left _ _) hlog
  have hCC' : C≤C' := (le_max_right 0 C).trans (le_add_of_nonneg_right hlog)
  refine ⟨hC',?_⟩
  intro r hr
  change ((r-1).factorial:ℝ)^d≤Real.exp (C'*(r:ℝ))*(T r:ℝ)
  by_cases hR : R≤r
  · exact (hlarge r hR hr).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC' (by positivity))) (by positivity))
  · have hrR : r<R := Nat.lt_of_not_ge hR
    have hT : (1:ℝ)≤T r := by exact_mod_cast hsmall r hr hrR
    have hfact : ((r-1).factorial:ℝ)^d≤B := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.factorial_le (show r-1≤R-1 by omega)
    have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
    have hlogC : Real.log B≤C' := le_add_of_nonneg_left (le_max_left _ _)
    have hex : B≤Real.exp (C'*(r:ℝ)) := by
      rw [←Real.exp_log hBpos]
      exact Real.exp_le_exp.mpr (hlogC.trans (by nlinarith))
    exact hfact.trans (hex.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hT))

end AsymptoticSierksma
