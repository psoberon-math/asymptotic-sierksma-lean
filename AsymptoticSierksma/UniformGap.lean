module
public import AsymptoticSierksma.AffineNearbyPrime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A dimension-independent base for the loss in the finite affine estimate,
under the explicit logarithmic preceding-prime bound. -/

@[expose] public section
namespace AsymptoticSierksma

theorem affine_uniform_of_gap {p r d T A : ℕ}
    (hd : 1≤d) (hr : 2≤r) (hp : 0<p) (hpr : p≤r)
    (hgap : ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤(r:ℝ))
    (hA : 16*Real.exp 2≤(A:ℝ))
    (hgeom : p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*T) :
    (r-1).factorial^d≤A^((r-1)*(d+1))*T := by
  let n := (r-1)*(d+1)
  let m := (p-1)*(d+1)
  let k := (r-p)*d
  have hm : m≤n := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hpr 1)
  have hrsub : r-1+1=r := Nat.sub_add_cancel (by omega)
  have hdim : 2*(r-1)≤n := by
    dsimp [n]
    nlinarith [Nat.mul_le_mul_left (r-1) hd]
  have hrn : r≤n := by omega
  have htwo : r+n≤2*n := by omega
  have hrd : r*d≤2*n := by
    dsimp [n]
    nlinarith [Nat.mul_le_mul_right d (show r≤2*(r-1) by omega)]
  have hrpos : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hgapd : (k:ℝ)*Real.log (r:ℝ)≤((r*d:ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_right hgap (show (0:ℝ)≤d by positivity)
    dsimp [k]
    push_cast
    nlinarith
  have hrpow : (r:ℝ)^k≤Real.exp ((2:ℝ)*n) := by
    calc
      _ = Real.exp ((k:ℝ)*Real.log (r:ℝ)) := by
        rw [Real.exp_nat_mul,Real.exp_log hrpos]
      _ ≤ Real.exp (((r*d:ℕ):ℝ)) := Real.exp_le_exp.mpr hgapd
      _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hrd)
  have hfour : (4:ℝ)^n*2^(2*n)=(16:ℝ)^n := by
    rw [pow_mul (2:ℝ) 2 n, ←mul_pow]
    norm_num
  have hexp : Real.exp ((2:ℝ)*n)=(Real.exp 2)^n := by
    rw [mul_comm,Real.exp_nat_mul]
  have hfactor : (4:ℝ)^m*2^(r+n)*(r:ℝ)^k≤(A:ℝ)^n := by
    calc
      _ ≤ (4:ℝ)^n*2^(2*n)*Real.exp ((2:ℝ)*n) := by
        gcongr <;> norm_num
      _ = (16*Real.exp 2)^n := by rw [hfour,hexp,←mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hA n
  have hfinite := affine_factorial_of_disk_inequality hp hpr hgeom
  have hcast : ((r-1).factorial:ℝ)^d≤(4:ℝ)^m*2^(r+n)*(r:ℝ)^k*(T:ℝ) := by
    exact_mod_cast hfinite
  have hfinal := hcast.trans (mul_le_mul_of_nonneg_right hfactor (show (0:ℝ)≤T by positivity))
  exact_mod_cast hfinal

end AsymptoticSierksma
