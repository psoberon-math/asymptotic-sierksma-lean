module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Algebraic consequences of the two-by-block recurrence

These are identities in an arbitrary commutative ring satisfying the stated
recurrence. They do not assume or assert a representation-ring realization.
-/

@[expose] public section
open scoped BigOperators

namespace AsymptoticSierksma

variable {R : Type*} [CommRing R]

/-- Staggered sums satisfy the same second-order recurrence. -/
theorem staggered_sum (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (f i + f (i + 1))) =
      (∑ i ∈ Finset.range (n + 2), f i) +
      (∑ i ∈ Finset.range n, f (i + 1)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_range_succ]
  ring

/-- Reflection at the projective endpoint follows from the two-by-block recurrence. -/
theorem fusion_reflection (J : ℕ → R) {p : ℕ} (_hp : 2 ≤ p)
    (h0 : J 0 = 0) (h1 : J 1 = 1) (hp0 : J p = 0)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    ∀ j, j < p → J (p - 1) * J j = J (p - j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro hj; simp [h0, hp0]
  | one => intro hj; simp [h1]
  | more j ih0 ih1 =>
    intro hj
    have hi0 := ih0 (by omega)
    have hi1 := ih1 (by omega)
    have hr1 := hrec (j + 1) (by omega) (by omega)
    have hr2 := hrec (p - (j + 1)) (by omega) (by omega)
    have hm1 : p - (j + 1) - 1 = p - (j + 2) := by omega
    have hp1 : p - (j + 1) + 1 = p - j := by omega
    simp only [Nat.add_sub_cancel, hm1, hp1] at hr1 hr2
    linear_combination -(J (p - 1)) * hr1 + J 2 * hi1 - hi0 + hr2

/-- The sum appearing in the small-block tensor rule. -/
def fusionSum (J : ℕ → R) (m n : ℕ) : R :=
  ∑ i ∈ Finset.range n, J (m - n + 1 + 2 * i)

/-- The candidate product sum obeys the block recurrence away from the endpoints. -/
theorem fusionSum_recurrence (J : ℕ → R) {p m n : ℕ}
    (hmn : n + 2 ≤ m) (hmp : m + (n + 2) ≤ p)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    J 2 * fusionSum J m (n + 1) = fusionSum J m (n + 2) + fusionSum J m n := by
  let f : ℕ → R := fun i => J (m - (n + 2) + 1 + 2 * i)
  calc
    J 2 * fusionSum J m (n + 1) =
        ∑ i ∈ Finset.range (n + 1), J 2 * J (m - (n + 1) + 1 + 2 * i) := by
      rw [fusionSum, Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), (f i + f (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hr := hrec (m - (n + 1) + 1 + 2 * i) (by omega) (by omega)
      rw [hr]
      dsimp [f]
      congr 1 <;> congr 1 <;> omega
    _ = (∑ i ∈ Finset.range (n + 2), f i) +
        (∑ i ∈ Finset.range n, f (i + 1)) := staggered_sum f n
    _ = fusionSum J m (n + 2) + fusionSum J m n := by
      unfold fusionSum
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f]
      congr 1
      omega

/-- Small-block product rule, proved by the recurrence alone. -/
theorem fusion_small_product (J : ℕ → R) {p : ℕ}
    (h0 : J 0 = 0) (h1 : J 1 = 1)
    (hrec : ∀ j, 1 ≤ j → j < p → J 2 * J j = J (j - 1) + J (j + 1)) :
    ∀ m n, n ≤ m → m + n ≤ p → J m * J n = fusionSum J m n := by
  intro m n
  induction n using Nat.twoStepInduction with
  | zero => intro _ _; simp [h0, fusionSum]
  | one =>
    intro hm hp
    simp only [h1, mul_one, fusionSum, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
    congr 1
    omega
  | more n ih0 ih1 =>
    intro hm hp
    have hi0 := ih0 (by omega) (by omega)
    have hi1 := ih1 (by omega) (by omega)
    have hr := hrec (n + 1) (by omega) (by omega)
    have hs := fusionSum_recurrence J hm hp hrec
    simp only [Nat.add_sub_cancel] at hr
    linear_combination -(J m) * hr + J 2 * hi1 - hi0 + hs

end AsymptoticSierksma
