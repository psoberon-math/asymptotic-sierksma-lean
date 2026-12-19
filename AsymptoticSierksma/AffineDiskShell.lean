module
public import AsymptoticSierksma.AffineDiskBoundary

/-! Quantitative nonvanishing for the actual affine outer shell. Inner
vertices stay in one proper face; outer vertices are nearby inward unit
directions. The argument applies to their literal barycentric combinations. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace AsymptoticSierksma

theorem affineDisk_near_unit_inner_lower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) (ε : ℝ) (hy : ‖y‖ = 1) (hv : ‖v-y‖ ≤ ε) :
    1-ε ≤ ⟪v,y⟫_ℝ := by
  have h := real_inner_le_norm (y-v) y
  rw [inner_sub_left,real_inner_self_eq_norm_sq,hy,one_pow,mul_one,norm_sub_rev] at h
  linarith

/-- Convex averages of outer unit vertices have norm at most one and retain
the common directional lower bound. -/
theorem affineDisk_outer_average_bounds {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → E) (w : I → ℝ) (y : E) (ε : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1) (hy : ‖y‖ = 1)
    (hnear : ∀ i ∈ s, ‖v i-y‖ ≤ ε) :
    ‖∑ i ∈ s, w i • v i‖ ≤ 1 ∧
      1-ε ≤ ⟪∑ i ∈ s, w i • v i,y⟫_ℝ := by
  constructor
  · calc
      ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, w i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i hi),hunit i hi,mul_one]
      _ = 1 := hsum
  · rw [sum_inner]
    simp only [real_inner_smul_left]
    calc
      1-ε = ∑ i ∈ s, w i*(1-ε) := by rw [← Finset.sum_mul,hsum,one_mul]
      _ ≤ ∑ i ∈ s, w i*⟪v i,y⟫_ℝ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (affineDisk_near_unit_inner_lower (v i) y ε hy (hnear i hi))
          (hw i hi))

/-- Every convex mixture of the inner test section and the outer inward
section is nonzero. Only the mesh, proper-face lower bound and scores enter. -/
theorem affineDisk_shell_mix_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A Y y : E) (δ M ε θ : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε)) (hA : δ ≤ ‖A‖) (hY : ‖Y‖ ≤ 1)
    (hscoreA : ⟪A,y⟫_ℝ ≤ M*ε) (hscoreY : 1-ε ≤ ⟪Y,y⟫_ℝ)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    θ • A + (1-θ) • (-Y) ≠ 0 := by
  intro hz
  have heq : θ • A = (1-θ) • Y := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using hz
  have hn := congrArg norm heq
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,
    abs_of_nonneg (sub_nonneg.mpr hθ.2)] at hn
  have hi := congrArg (fun z => ⟪z,y⟫_ℝ) heq
  simp only [real_inner_smul_left] at hi
  have hnorm : θ*δ ≤ 1-θ := by
    calc
      θ*δ ≤ θ*‖A‖ := mul_le_mul_of_nonneg_left hA hθ.1
      _ = (1-θ)*‖Y‖ := hn
      _ ≤ 1-θ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hθ.2)
  have hscore : (1-θ)*(1-ε) ≤ θ*(M*ε) := by
    calc
      (1-θ)*(1-ε) ≤ (1-θ)*⟪Y,y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hscoreY (sub_nonneg.mpr hθ.2)
      _ = θ*⟪A,y⟫_ℝ := hi.symm
      _ ≤ θ*(M*ε) := mul_le_mul_of_nonneg_left hscoreA hθ.1
  have hθpos : 0 < θ := by
    by_contra h
    have hzθ : θ = 0 := le_antisymm (le_of_not_gt h) hθ.1
    rw [hzθ] at hscore
    nlinarith
  have hn' := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ 1-ε by linarith)
  have hm' := mul_lt_mul_of_pos_left hmesh hθpos
  nlinarith

/-- The actual outer vertex average can be used directly, with no choice
of an averaged unit direction and no extra assumption on its normalization. -/
theorem affineDisk_shell_outer_average_ne_zero {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (v : I → E) (w : I → ℝ) (A y : E) (δ M ε θ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hunit : ∀ i ∈ s, ‖v i‖ = 1) (hy : ‖y‖ = 1)
    (hnear : ∀ i ∈ s, ‖v i-y‖ ≤ ε) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε)) (hA : δ ≤ ‖A‖)
    (hscoreA : ⟪A,y⟫_ℝ ≤ M*ε) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    θ • A + (1-θ) • (-(∑ i ∈ s, w i • v i)) ≠ 0 := by
  obtain ⟨hn,hi⟩ := affineDisk_outer_average_bounds s v w y ε hw hsum hunit hy hnear
  exact affineDisk_shell_mix_ne_zero A _ y δ M ε θ hδ hε hmesh hA hn hscoreA hi hθ

end AsymptoticSierksma
