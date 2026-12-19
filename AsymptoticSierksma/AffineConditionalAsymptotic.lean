module
public import AsymptoticSierksma.AffineAllR
public import AsymptoticSierksma.AffineSmallParts
public import AsymptoticSierksma.AffineNearbyPrimeExponential

/-! Uniform affine factorial growth, conditional only on an explicitly
quantified numerical preceding-prime estimate. No prime-location theorem is
asserted or axiomatized here. The finite geometry and all small values of the
number of parts are discharged by the certified affine theorems. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The finite affine theorem itself supplies an actual unordered partition
for every positive number of parts, including all repeated vertex images. -/
theorem affine_partition_exists_all_r (r d : ℕ) [NeZero r]
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    1≤tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  by_cases hr : r≤2
  · exact affine_small_parts_exists r d hr x
  · have h := affine_all_r_sierksma r 3 d (by decide) (by omega) x
    by_contra hn
    have hz : tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)=0 := by omega
    rw [hz,mul_zero] at h
    have hp : 0<3^((3-1)*(d+1)) := pow_pos (by omega) _
    omega

/-- An explicit uniform loss, including every number of parts below the
cutoff. The coarse factorial term is used only for finitely many small values. -/
def affineUniformLoss (d R : ℕ) (C : ℝ) : ℝ :=
  max (affineNearbyPrimeLoss d C) ((R.factorial:ℝ)^d)

theorem affineUniformLoss_nonneg (d R : ℕ) (C : ℝ) : 0≤affineUniformLoss d R C :=
  (by positivity : (0:ℝ)≤(R.factorial:ℝ)^d).trans (le_max_right _ _)

/-- The exact uniform factorial estimate from the displayed preceding-prime
hypothesis. Its only non-geometric input is the existence of those primes
with the stated logarithmic gap. All finite exceptions are handled internally. -/
theorem affine_uniform_factorial_of_preceding_primes (d R : ℕ) (C : ℝ)
    (hgap : ∀r : ℕ,R≤r →∃p : ℕ,p.Prime ∧ 2<p ∧ p≤r ∧
      ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ))
    (r : ℕ) [NeZero r] (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    ((r-1).factorial:ℝ)^d≤Real.exp (affineUniformLoss d R C*(r:ℝ))*
      (tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x):ℝ) := by
  have hr : (0:ℝ)<r := by exact_mod_cast NeZero.pos r
  have hT : (1:ℝ)≤(tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x):ℝ) := by
    exact_mod_cast affine_partition_exists_all_r r d x
  by_cases hR : R≤r
  · obtain ⟨p,hp,hp2,hpr,hg⟩ := hgap r hR
    letI : Fact p.Prime := ⟨hp⟩
    have h := affine_exponential_of_disk_inequality hp.pos hpr C hg
      (affine_all_r_sierksma r p d hp2 hpr x)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hr)
  · have hfact : (r-1).factorial^d≤R.factorial^d :=
      Nat.pow_le_pow_left (Nat.factorial_le (by omega)) d
    have hfact' : ((r-1).factorial:ℝ)^d≤(R.factorial:ℝ)^d := by exact_mod_cast hfact
    have hr1 : (1:ℝ)≤r := by exact_mod_cast NeZero.pos r
    have hmul : affineUniformLoss d R C≤affineUniformLoss d R C*(r:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 (affineUniformLoss_nonneg d R C)
    have hsmall : (R.factorial:ℝ)^d≤Real.exp (affineUniformLoss d R C*(r:ℝ)) := by
      have hc : (R.factorial:ℝ)^d≤affineUniformLoss d R C := le_max_right _ _
      have he := Real.add_one_le_exp (affineUniformLoss d R C*(r:ℝ))
      linarith
    exact hfact'.trans (hsmall.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hT
        (le_of_lt (Real.exp_pos (affineUniformLoss d R C*(r:ℝ))))))

/-- Uniform constant formulation: after fixing dimension, cutoff, and gap
constant, the same nonnegative loss works for every positive number of parts
and every critical affine configuration. -/
theorem exists_affine_uniform_loss_of_preceding_primes (d R : ℕ) (C : ℝ)
    (hgap : ∀r : ℕ,R≤r →∃p : ℕ,p.Prime ∧ 2<p ∧ p≤r ∧
      ((r-p:ℕ):ℝ)*Real.log (r:ℝ)≤C*(r:ℝ)) :
    ∃C' : ℝ,0≤C' ∧ ∀r : ℕ,[NeZero r] →
      ∀x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ,
      ((r-1).factorial:ℝ)^d≤Real.exp (C'*(r:ℝ))*
        (tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x):ℝ) := by
  exact ⟨affineUniformLoss d R C,affineUniformLoss_nonneg d R C,
    fun r _ x=>affine_uniform_factorial_of_preceding_primes d R C hgap r x⟩

end AsymptoticSierksma
