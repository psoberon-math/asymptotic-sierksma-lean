module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Exponential decay dominates a polynomial even when the available inequalities
are restricted to the primes exceeding a prescribed dimension. -/
theorem selection_prime_growth (d t : ℕ) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 < C)
    (bound : ∀ p : ℕ, p.Prime → d < p → C ≤ (p : ℝ)^t * q^p) : 1 ≤ q := by
  by_contra! h
  have lim := tendsto_pow_const_mul_const_pow_of_abs_lt_one t (by rwa [abs_of_nonneg hq] : |q| < 1)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (lim.eventually_lt_const hC)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max n (d+1))
  exact (not_lt_of_ge (bound p hprime (by omega))) (hn p (by omega))

/-- The equal-block multinomial term is at most the number of all words. -/
theorem selection_multinomial_upper (b r : ℕ) :
    Nat.multinomial Finset.univ (fun _ : Fin b => r) ≤ b^(b*r) := by
  classical
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin b)) (fun _ => (1:ℕ)) (b*r)
  simp only [one_pow, Finset.prod_const_one, mul_one, Nat.cast_id, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [h]
  exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k)
    (fun _ _ => Nat.zero_le _) (by simp [Finset.mem_piAntidiag])

/-- After multiplying the prime and block-probability bounds and cancelling
factorials, taking the limit costs only a polynomial factor in the prime. -/
theorem selection_limit_of_finite_bound (d : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (bound : ∀ p : ℕ, p.Prime → d < p →
      (p:ℝ)^((p-1)*(d+1)) * (Nat.factorial (d+1):ℝ)^p ≤
        (4:ℝ)^((p-1)*(d+1)) * (Nat.factorial ((d+1)*p):ℝ) *
          (p.choose d:ℝ) * α^(p-d)) :
    (Nat.factorial (d+1):ℝ) ≤ (4*((d+1:ℕ):ℝ))^(d+1) * α := by
  let b := d+1
  let F : ℝ := Nat.factorial b
  let D : ℝ := (4*(b:ℝ))^b
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos b
  have hb : 0 < b := Nat.succ_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 < α := by
    by_contra! hn
    obtain rfl := le_antisymm hn hα
    obtain ⟨p,hp,hh⟩ := Nat.exists_infinite_primes (d+1)
    have H := bound p hh (by omega)
    rw [zero_pow (by omega : p-d ≠ 0),mul_zero] at H
    have : 0 < (p:ℝ)^((p-1)*(d+1)) * (Nat.factorial (d+1):ℝ)^p := by
      have : 0 < (p:ℝ) := by exact_mod_cast hh.pos
      positivity
    linarith
  have hg := selection_prime_growth d (b+d) (q := D*α/F) (C := α^d)
    (by positivity) (pow_pos ha _) (by
      intro p hp hdp
      have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      have H := bound p hp hdp
      change (p:ℝ)^((p-1)*b) * F^p ≤ _ at H
      have hfac : (Nat.factorial (b*p):ℝ) ≤ ((b:ℝ)*(p:ℝ))^(b*p) := by
        exact_mod_cast Nat.factorial_le_pow (b*p)
      have hch : (p.choose d:ℝ) ≤ (p:ℝ)^d := by exact_mod_cast Nat.choose_le_pow p d
      have hfour : (4:ℝ)^((p-1)*b) ≤ 4^(b*p) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [Nat.mul_comm b p]
        exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      have htotal : (p:ℝ)^((p-1)*b)*F^p ≤ (4:ℝ)^(b*p) *
          ((b:ℝ)*(p:ℝ))^(b*p) * (p:ℝ)^d * α^(p-d) :=
        H.trans (by gcongr)
      have e : b*p = (p-1)*b+b := by
        have h : p-1+1=p := by omega
        calc b*p = (p-1+1)*b := by rw [h, Nat.mul_comm]
             _ = _ := by ring
      have ep : (p:ℝ)^(b*p) = (p:ℝ)^((p-1)*b)*(p:ℝ)^b := by rw [e,pow_add]
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hF _)]
      apply (le_of_mul_le_mul_left ?_ (pow_pos hp' ((p-1)*b)))
      have G := mul_le_mul_of_nonneg_right htotal (pow_nonneg hα d)
      rw [mul_assoc _ (α^(p-d)), ← pow_add, Nat.sub_add_cancel hdp.le] at G
      dsimp only [D]
      rw [mul_pow (b:ℝ) (p:ℝ),ep] at G
      rw [pow_add, mul_pow, ← pow_mul, mul_pow]
      convert G using 1 <;> ring)
  exact (le_div_iff₀ hF).mp hg |> fun h => by simpa only [one_mul] using h
end AsymptoticSierksma
