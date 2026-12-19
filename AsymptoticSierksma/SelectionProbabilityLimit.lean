module
public import AsymptoticSierksma.SelectionLimit
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The exact normalization of the uniform equal-block count, with the
multinomial written with d+1 entries, each equal to r. -/
theorem selection_equal_block_ratio (d r : ℕ) (hr : 0 < r) :
    ((Nat.factorial ((d+1)*r) : ℝ) /
      ((Nat.factorial r : ℝ)*(Nat.factorial (d+1):ℝ)^r)) /
        (Nat.factorial (r-1) : ℝ)^d =
    (r:ℝ)^d / (Nat.factorial (d+1):ℝ)^r *
      (Nat.multinomial Finset.univ (fun _ : Fin (d+1) => r) : ℝ) := by
  have H := Nat.multinomial_spec Finset.univ (fun _ : Fin (d+1) => r)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at H
  rw [← H]
  push_cast
  cases r with
  | zero => omega
  | succ t =>
    simp only [Nat.succ_sub_one, Nat.factorial_succ t, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
    simp only [mul_pow]
    ring

/-- Combining the finite double count with the prime lower bound. -/
theorem selection_constant_of_probability (d : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hfinite : ∀ p : ℕ, p.Prime → d < p →
      ∃ L : ℝ, (p:ℝ)^((p-1)*(d+1)) ≤
        (4:ℝ)^((p-1)*(d+1))*(Nat.factorial (p-1):ℝ)*L ∧
        L*((Nat.factorial p:ℝ)*(Nat.factorial (d+1):ℝ)^p) /
          (Nat.factorial (p*(d+1)):ℝ) ≤ (p.choose d:ℝ)*α^(p-d)) :
    (Nat.factorial (d+1):ℝ) ≤ (4*((d+1:ℕ):ℝ))^(d+1)*α := by
  apply selection_limit_of_finite_bound d hα
  intro p hp hd
  obtain ⟨L,hL,hpr⟩ := hfinite p hp hd
  have hL0 : 0 ≤ L := by
    by_contra! hn
    have : 4^((p-1)*(d+1)) * (Nat.factorial (p-1):ℝ)*L < 0 := mul_neg_of_pos_of_neg (by positivity) hn
    exact (not_lt_of_ge (by positivity : (0:ℝ) ≤ (p:ℝ)^((p-1)*(d+1)))) (hL.trans_lt this)
  have hh := (div_le_iff₀ (by positivity)).mp hpr
  have hfac : (Nat.factorial (p-1) : ℝ) ≤ Nat.factorial p := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le p 1)
  calc
    _ ≤ ((4:ℝ)^((p-1)*(d+1))*(Nat.factorial (p-1):ℝ)*L) * (Nat.factorial (d+1):ℝ)^p := by gcongr
    _ ≤ ((4:ℝ)^((p-1)*(d+1))*(Nat.factorial p:ℝ)*L) * (Nat.factorial (d+1):ℝ)^p := by gcongr
    _ = (4:ℝ)^((p-1)*(d+1))*(L*((Nat.factorial p:ℝ)*(Nat.factorial (d+1):ℝ)^p)) := by ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 4^((p-1)*(d+1)))
      rw [Nat.mul_comm p (d+1)] at H
      convert H using 1 <;> ring
end AsymptoticSierksma
