module
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic
@[expose] public section
namespace AsymptoticSierksma

/-- Delete one entire color and one anchor from each of the remaining colors. -/
theorem card_nonanchor_complement {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) (b : C) :
    Fintype.card {i // w i ≠ b ∧ i ≠ a (w i)} + Fintype.card {c : C // c ≠ b} +
      Fintype.card {i // w i = b} = Fintype.card I := by
  let J := {i // w i ≠ b ∧ i ≠ a (w i)}
  let D := {c : C // c ≠ b}
  let B := {i // w i = b}
  let f : (J ⊕ D) ⊕ B → I := Sum.elim (Sum.elim Subtype.val (fun c => a c.val)) Subtype.val
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      rcases u with (u|u)|u <;> rcases v with (v|v)|v <;> dsimp [f] at h
      all_goals have := u.property
      all_goals have := v.property
      all_goals first | congr 1 <;> congr 1 <;> exact Subtype.ext h | grind
    · intro i
      by_cases h : w i = b
      · exact ⟨.inr ⟨i,h⟩,rfl⟩
      by_cases h' : i = a (w i)
      · exact ⟨.inl (.inr ⟨w i,h⟩),h'.symm⟩
      exact ⟨.inl (.inl ⟨i,h,h'⟩),rfl⟩
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.ofBijective f hf)
end AsymptoticSierksma
