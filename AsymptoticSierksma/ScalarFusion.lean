module

public import AsymptoticSierksma.FusionRecurrence
public import AsymptoticSierksma.BlockBounds

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The small-block list solves the discrete wave equation, for any scalar weights. -/
theorem fusionSum_wave (w : ℕ → ℤ) (m n : ℕ) (hm : n + 2 ≤ m) :
    fusionSum w (m - 1) (n + 1) + fusionSum w (m + 1) (n + 1) =
      fusionSum w m (n + 2) + fusionSum w m n := by
  let f : ℕ → ℤ := fun i => w (m - (n + 2) + 1 + 2 * i)
  have he0 : fusionSum w (m - 1) (n + 1) = ∑ i ∈ Finset.range (n+1), f i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  have he1 : fusionSum w (m + 1) (n + 1) = ∑ i ∈ Finset.range (n+1), f (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  have he2 : fusionSum w m n = ∑ i ∈ Finset.range n, f (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    congr 1
    omega
  rw [he0, he1, he2, ← Finset.sum_add_distrib, staggered_sum]
  rfl

/-- Scalar small-block fusion follows from the wave recurrence, without
constructing a representation ring or using block-multiplicity uniqueness. -/
theorem scalarFusion_small (F : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (p : ℕ)
    (hzero : ∀ r, F r 0 = 0) (hone : ∀ r, r < p → F r 1 = w r)
    (hrec : ∀ r s, 1 ≤ r → r < p → 1 ≤ s → s < p →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1)) :
    ∀ m n, n ≤ m → m + n ≤ p → m < p → F m n = fusionSum w m n := by
  intro m n
  induction n using Nat.twoStepInduction generalizing m with
  | zero => intro hm hp hmp; simp [hzero, fusionSum]
  | one =>
    intro hm hp hmp
    rw [hone m hmp]
    simp only [fusionSum, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
    congr 1
    omega
  | more n ih0 ih1 =>
    intro hm hp hmp
    have hi0 := ih0 m (by omega) (by omega) hmp
    have hil := ih1 (m-1) (by omega) (by omega) (by omega)
    have hir := ih1 (m+1) (by omega) (by omega) (by omega)
    have hr := hrec m (n+1) (by omega) hmp (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    rw [hi0, hil, hir] at hr
    have hs := fusionSum_wave w m n hm
    linear_combination hs - hr

/-- Reflection of the initial weight vector propagates through the scalar
wave recurrence on the finite path. -/
theorem scalarFusion_reflection (F : ℕ → ℕ → ℤ) (p : ℕ)
    (hzero : ∀ s, F 0 s = 0)
    (hone : ∀ s, s ≤ p → F 1 s = (min s (p-s) : ℕ))
    (hleft : ∀ r, F r 0 = 0) (hright : ∀ r, r < p → F r p = 0)
    (hrec : ∀ r s, 1 ≤ r → r < p → 1 ≤ s → s < p →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1)) :
    ∀ r, r < p → ∀ s, s ≤ p → F r (p-s) = F r s := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro hr s hs; simp [hzero]
  | one =>
    intro hr s hs
    rw [hone _ (by omega), hone _ hs]
    congr 1
    have h : p - (p-s) = s := by omega
    rw [h, min_comm]
  | more r ih0 ih1 =>
    intro hr s hs
    by_cases hs0 : s = 0
    · subst s; simp [hleft, hright _ hr]
    by_cases hsp : s = p
    · subst s; simp [hleft, hright _ hr]
    have hslo : 1 ≤ s := by omega
    have hshi : s < p := by omega
    have h1 := hrec (r+1) s (by omega) (by omega) hslo hshi
    have h2 := hrec (r+1) (p-s) (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    have helo : p-s+1 = p-(s-1) := by omega
    have hehi : p-s-1 = p-(s+1) := by omega
    rw [helo, hehi, ih1 (by omega) (s-1) (by omega),
      ih1 (by omega) (s+1) (by omega), ih0 (by omega) s hs] at h2
    linear_combination h2 - h1

/-- The projective endpoint is zero by the boundary two-by-block recurrence;
no separate theorem about tensoring arbitrary modules with free modules is needed. -/
theorem scalarFusion_projective_boundary (F : ℕ → ℕ → ℤ) (p : ℕ)
    (hzero : F 0 p = 0) (hone : F 1 p = 0)
    (hrec : ∀ r, 1 ≤ r → r < p →
      F (r+1) p + F (r-1) p = 2 * F r p) :
    ∀ r, r ≤ p → F r p = 0 := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro hr; exact hzero
  | one => intro hr; exact hone
  | more r ih0 ih1 =>
    intro hr
    have h := hrec (r+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [ih0 (by omega), ih1 (by omega)] at h
    simpa [Nat.add_assoc] using h

/-- The scalar value of tensoring with a half-sized block, from the actual
block recurrence and additivity alone. -/
theorem scalarFusion_half_eq (F : ℕ → ℕ → ℤ) (a : ℕ) (ha : 1 ≤ a)
    (hzero : ∀ s, F 0 s = 0)
    (hone : ∀ s, s ≤ 2*a+1 → F 1 s = (min s (2*a+1-s) : ℕ))
    (hleft : ∀ r, F r 0 = 0)
    (hright : ∀ r, r < 2*a+1 → F r (2*a+1) = 0)
    (hcol : ∀ r, r < 2*a+1 → F r 1 = (min r (2*a+1-r) : ℕ))
    (hrec : ∀ r s, 1 ≤ r → r < 2*a+1 → 1 ≤ s → s < 2*a+1 →
      F (r+1) s + F (r-1) s = F r (s+1) + F r (s-1))
    (s : ℕ) (hs : s ≤ 2*a+1) : F a s = (fusionWeight a s : ℕ) := by
  let t := min s (2*a+1-s)
  have ht : t ≤ a := by dsimp [t]; omega
  have he : F a s = F a t := by
    by_cases hst : s ≤ 2*a+1-s
    · simp only [t, min_eq_left hst]
    · dsimp [t]
      rw [min_eq_right (by omega)]
      exact (scalarFusion_reflection F (2*a+1) hzero hone hleft hright hrec a
        (by omega) s hs).symm
  rw [he]
  have hsmall := scalarFusion_small F (fun s => (min s (2*a+1-s) : ℕ))
    (2*a+1) hleft hcol hrec a t ht (by omega) (by omega)
  rw [hsmall]
  unfold fusionWeight shortFusionWeight fusionSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  congr 1
  dsimp [t] at ht hi' ⊢
  omega

/-- The exact integer identity giving the blockwise expansion bound. -/
theorem scalarFusion_half_exact (F : ℕ → ℕ → ℤ) (a : ℕ)
    (hhalf : ∀ s, s ≤ 2*a+1 → F a s = (fusionWeight a s : ℕ))
    (s : ℕ) (hs : s ≤ 2*a+1) :
    2 * F a s = (s : ℤ) * ((2*a+1-s : ℕ) : ℤ) := by
  rw [hhalf s hs]
  exact_mod_cast fusionWeight_exact a s hs

end AsymptoticSierksma
