module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

/-! Finite padding of bounded blocks, with an actual inverse on the old labels. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Extend an injection to an equivalence by adjoining exactly the missing labels. -/
theorem exists_equiv_sum_extension {I E J : Type*} [Fintype I] [Fintype E]
    [Fintype J] (f : I ↪ J)
    (hcard : Fintype.card I + Fintype.card E = Fintype.card J) :
    ∃ e : I ⊕ E ≃ J, ∀ i, e (Sum.inl i) = f i := by
  classical
  have hrange : Fintype.card (Set.range f) = Fintype.card I :=
    (Fintype.card_congr (Equiv.ofInjective f f.injective)).symm
  have hrest : Fintype.card E = Fintype.card {j : J // j ∉ Set.range f} := by
    rw [Fintype.card_subtype_compl, hrange]
    omega
  let rest := Fintype.equivOfCardEq hrest
  let e : I ⊕ E ≃ J :=
    ((Equiv.sumCongr (Equiv.ofInjective f f.injective) rest).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range f)))
  exact ⟨e, fun _ => rfl⟩

/-- A bounded coloring embeds, fiber by fiber, in the equal-size block slots. -/
theorem exists_block_slot_embedding {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (s : ℕ) (c : I → C)
    (hbound : ∀ a, Fintype.card {i // c i = a} ≤ s) :
    ∃ e : I ↪ C × Fin s, ∀ i, (e i).1 = c i := by
  classical
  have hex (a : C) : Nonempty ({i // c i = a} ↪ Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hbound a)
  let e (a : C) := Classical.choice (hex a)
  let f : I ↪ C × Fin s :=
    (Equiv.sigmaFiberEquiv c).symm.toEmbedding |>.trans
      ((Function.Embedding.sigmaMap (Function.Embedding.refl C) e).trans
        (Equiv.sigmaEquivProd C (Fin s)).toEmbedding)
  exact ⟨f, fun _ => rfl⟩

/-- Append the deficit labels and fill every block to size `s`.
The equivalence records the actual labeled slots, not just cardinalities. -/
theorem exists_padded_block_equiv {I E C : Type*} [Fintype I] [Fintype E]
    [Fintype C] [DecidableEq C] (s : ℕ) (c : I → C)
    (hbound : ∀ a, Fintype.card {i // c i = a} ≤ s)
    (hcard : Fintype.card I + Fintype.card E = Fintype.card C * s) :
    ∃ e : I ⊕ E ≃ C × Fin s, ∀ i, (e (Sum.inl i)).1 = c i := by
  obtain ⟨f, hf⟩ := exists_block_slot_embedding s c hbound
  obtain ⟨e, he⟩ := exists_equiv_sum_extension f (by simpa using hcard)
  exact ⟨e, fun i => by rw [he]; exact hf i⟩

/-- Deleting the appended labels recovers the original unordered blocks.
Consequently any choice of padded extensions is injective on partitions. -/
theorem padded_partition_recovery {I E C : Type*}
    {c d : I → C} {e f : I ⊕ E → C}
    (he : ∀ i, e (Sum.inl i) = c i) (hf : ∀ i, f (Sum.inl i) = d i)
    (h : Setoid.ker e = Setoid.ker f) : Setoid.ker c = Setoid.ker d := by
  apply Setoid.ext
  intro i j
  have hij : e (Sum.inl i) = e (Sum.inl j) ↔
      f (Sum.inl i) = f (Sum.inl j) := by
    change (Setoid.ker e).r _ _ ↔ (Setoid.ker f).r _ _
    rw [h]
  change c i = c j ↔ d i = d j
  simpa only [he, hf] using hij

/-- The critical Tverberg number leaves exactly `d` empty equal-block slots. -/
theorem critical_padding_card (r d : ℕ) (hr : 1 ≤ r) :
    ((r - 1) * (d + 1) + 1) + d = r * (d + 1) := by
  have h : r = (r - 1) + 1 := by omega
  conv_rhs => rw [h]
  ring

end AsymptoticSierksma
