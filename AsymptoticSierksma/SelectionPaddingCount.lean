module
public import AsymptoticSierksma.SelectionPadding
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Reorder the blocks and independently reorder their internal slots. -/
def blockSlotPermutation {C S : Type*} (σ : Equiv.Perm C)
    (τ : C → Equiv.Perm S) : Equiv.Perm (C × S) :=
  (Equiv.prodCongrRight τ).trans (Equiv.prodCongr σ (Equiv.refl S))

@[simp] theorem blockSlotPermutation_apply {C S : Type*} (σ : Equiv.Perm C)
    (τ : C → Equiv.Perm S) (c : C) (s : S) :
    blockSlotPermutation σ τ (c,s) = (σ c,τ c s) := rfl

theorem blockSlotPermutation_injective {C S : Type*} [Nonempty S] :
    Function.Injective (fun z : Equiv.Perm C × (C → Equiv.Perm S) =>
      blockSlotPermutation z.1 z.2) := by
  intro z w h
  have hσ : z.1 = w.1 := by
    ext c
    exact congrArg Prod.fst (Equiv.congr_fun h (c,Classical.choice inferInstance))
  have hτ : z.2 = w.2 := by
    funext c
    ext s
    exact congrArg Prod.snd (Equiv.congr_fun h (c,s))
  exact Prod.ext hσ hτ

/-- Each distinct balanced partition has at least `r! (s!)^r` distinct
permutation realizations. The partition condition ensures these families
are disjoint, so no arbitrary choice of padding creates overcounting. -/
theorem balanced_realizations_card_lower {P C S : Type*} [Fintype P]
    [Fintype C] [Fintype S] [Nonempty S]
    (e : P → Equiv.Perm (C × S))
    (hpart : ∀ i j, Setoid.ker (fun x => (e i x).1) =
      Setoid.ker (fun x => (e j x).1) → i = j)
    (Good : Equiv.Perm (C × S) → Prop)
    (hgood : ∀ i σ τ, Good ((e i).trans (blockSlotPermutation σ τ))) :
    Fintype.card P * (Fintype.card C).factorial *
      ((Fintype.card S).factorial ^ Fintype.card C) ≤
      Nat.card {π // Good π} := by
  classical
  let f : P × (Equiv.Perm C × (C → Equiv.Perm S)) → {π //Good π} :=
    fun z => ⟨(e z.1).trans (blockSlotPermutation z.2.1 z.2.2),hgood _ _ _⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,σ,τ⟩ ⟨j,σ',τ'⟩ h
    have he : (e i).trans (blockSlotPermutation σ τ) =
        (e j).trans (blockSlotPermutation σ' τ') := congrArg Subtype.val h
    have hij : i = j := hpart i j (by
      apply Setoid.ext
      intro x y
      change (e i x).1 = (e i y).1 ↔ (e j x).1 = (e j y).1
      have hx := congrArg Prod.fst (Equiv.congr_fun he x)
      have hy := congrArg Prod.fst (Equiv.congr_fun he y)
      change σ (e i x).1 = σ' (e j x).1 at hx
      change σ (e i y).1 = σ' (e j y).1 at hy
      rw [← σ.injective.eq_iff, hx, hy, σ'.injective.eq_iff])
    subst j
    have hw : blockSlotPermutation σ τ = blockSlotPermutation σ' τ' := by
      apply Equiv.ext
      intro z
      obtain ⟨x,rfl⟩ := (e i).surjective z
      exact Equiv.congr_fun he x
    have hh := @blockSlotPermutation_injective C S _ (σ,τ) (σ',τ') hw
    exact Prod.ext rfl hh
  have hc := Fintype.card_le_of_injective f hinj
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,mul_assoc] using hc

/-- Finite-index form, with the slot factorials exposed before instantiation. -/
theorem balanced_realizations_fin_card_lower {P : Type*} [Fintype P]
    (r s : ℕ) [Nonempty (Fin s)]
    (e : P → Equiv.Perm (Fin r × Fin s))
    (hpart : ∀ i j, Setoid.ker (fun x => (e i x).1) =
      Setoid.ker (fun x => (e j x).1) → i = j)
    (Good : Equiv.Perm (Fin r × Fin s) → Prop)
    (hgood : ∀ i σ τ, Good ((e i).trans (blockSlotPermutation σ τ))) :
    Fintype.card P * r.factorial * s.factorial^r ≤ Nat.card {π //Good π} := by
  simpa only [Fintype.card_fin] using balanced_realizations_card_lower e hpart Good hgood

/-- Exchangeability is a finite double count: any collection of bijections
of the sample space preserves the total number of successful samples. -/
theorem exchangeable_sample_card_lower {X G : Type*} [Fintype X] [Fintype G]
    (act : G → Equiv.Perm X) (P : X → Prop) (B : ℕ)
    (hB : ∀ x, B ≤ Fintype.card {g // P (act g x)}) :
    Fintype.card X * B ≤ Fintype.card G * Fintype.card {x //P x} := by
  classical
  have hf (g : G) : Fintype.card {x //P (act g x)} = Fintype.card {x //P x} := by
    exact Fintype.card_congr ((act g).subtypeEquiv (fun _ => Iff.rfl))
  calc
    _ = ∑ _x : X, B := by simp [mul_comm]
    _ ≤ ∑ x : X, Fintype.card {g //P (act g x)} := Finset.sum_le_sum (fun x _ => hB x)
    _ = ∑ g : G, Fintype.card {x //P (act g x)} := by
      simp only [Fintype.card_subtype,Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hf]

end AsymptoticSierksma
