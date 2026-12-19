module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-! The surviving monomial of a triangular product, directly in a ring
with coordinate dimension truncations. Algebraic independence is not used. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def choiceMultiplicity {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (b : B) : ℕ := (Finset.univ.filter (fun a => f a=b)).card

theorem sum_choiceMultiplicity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) :
    ∑ b, choiceMultiplicity f b = Fintype.card A := by
  unfold choiceMultiplicity
  exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := f) (fun _ _ => Finset.mem_univ _)).symm

theorem sum_choice_weight {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (w : B → ℕ) :
    ∑ b, choiceMultiplicity f b * w b = ∑ a, w (f a) := by
  simpa [choiceMultiplicity] using Finset.sum_fiberwise' Finset.univ f w

/-- A downward choice in every factor cannot fit all the original
multiplicity caps unless every choice is the original leading coordinate. -/
theorem choice_eq_leading_of_caps {A : Type*} [Fintype A]
    {k : ℕ} (lead choice : A → Fin k)
    (hdown : ∀ a, choice a ≤ lead a)
    (hcap : ∀ j, choiceMultiplicity choice j ≤ choiceMultiplicity lead j) :
    choice = lead := by
  have hsum : ∑ j, choiceMultiplicity choice j = ∑ j, choiceMultiplicity lead j := by
    rw [sum_choiceMultiplicity, sum_choiceMultiplicity]
  have hcounts : ∀ j, choiceMultiplicity choice j = choiceMultiplicity lead j := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hcap j)).mp hsum j (Finset.mem_univ j)
  have hweight : ∑ a, (choice a).val = ∑ a, (lead a).val := by
    rw [← sum_choice_weight choice Fin.val, ← sum_choice_weight lead Fin.val]
    simp_rw [hcounts]
  funext a
  apply Fin.ext
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => (show (choice a).val ≤ (lead a).val from hdown a))).mp hweight a (Finset.mem_univ a)

theorem prod_choice_eq_powers {R A B : Type*} [CommMonoid R]
    [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (t : B → R) :
    ∏ a, t (f a) = ∏ b, t b ^ choiceMultiplicity f b := by
  simpa [choiceMultiplicity] using (Finset.prod_fiberwise' Finset.univ f t).symm

/-- The character-product calculation after the coordinate dimension
truncations. Every nonleading term exceeds a cap and vanishes. -/
theorem triangular_product_truncated {R A : Type*} [CommSemiring R]
    [Fintype A] [DecidableEq A] {k : ℕ}
    (lead : A → Fin k) (c : A → Fin k → R) (t : Fin k → R)
    (htri : ∀ a j, lead a < j → c a j = 0)
    (hnil : ∀ j, t j ^ (choiceMultiplicity lead j + 1) = 0) :
    (∏ a, ∑ j, c a j * t j) =
      (∏ a, c a (lead a)) * ∏ j, t j ^ choiceMultiplicity lead j := by
  classical
  rw [Fintype.prod_sum]
  have hv (choice : A → Fin k) (hne : choice ≠ lead) :
      (∏ a, c a (choice a) * t (choice a)) = 0 := by
    by_cases hdown : ∀ a, choice a ≤ lead a
    · have hncap : ¬ ∀ j, choiceMultiplicity choice j ≤ choiceMultiplicity lead j :=
        fun hc => hne (choice_eq_leading_of_caps lead choice hdown hc)
      push_neg at hncap
      obtain ⟨j,hj⟩ := hncap
      rw [Finset.prod_mul_distrib, prod_choice_eq_powers]
      have hz : t j ^ choiceMultiplicity choice j = 0 := by
        have he : choiceMultiplicity choice j =
            choiceMultiplicity lead j + 1 +
            (choiceMultiplicity choice j - (choiceMultiplicity lead j + 1)) := by omega
        rw [he, pow_add, hnil, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
    · push_neg at hdown
      obtain ⟨a,ha⟩ := hdown
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [htri a (choice a) ha, zero_mul])
  rw [Finset.sum_eq_single lead]
  · rw [Finset.prod_mul_distrib, prod_choice_eq_powers]
  · intro choice _ hne
    exact hv choice hne
  · simp

end AsymptoticSierksma
