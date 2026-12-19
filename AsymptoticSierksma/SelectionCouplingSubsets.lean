module
public import AsymptoticSierksma.SelectionCouplingUniform
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Uniform labeled subsets, allowing coincident locations in a configuration. -/
abbrev FixedSizeLabelSubset (α : Type*) (k : ℕ) := {s : Finset α // s.card=k}

def firstDistinctSubset {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) : FixedSizeLabelSubset α k :=
  ⟨Finset.univ.map (firstDistinctInjection hk x π),by simp⟩

theorem firstDistinctSubset_contains_sample {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) :
    Set.range x ⊆ (firstDistinctSubset hk x π).val := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := firstDistinctInjection_range hk x π ⟨i,rfl⟩
  exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩

theorem firstDistinctSubset_map {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) (τ : Equiv.Perm α) :
    (firstDistinctSubset hk (τ ∘ x) (π.trans τ)).val =
      (firstDistinctSubset hk x π).val.map τ.toEmbedding := by
  simp only [firstDistinctSubset,firstDistinctInjection_map,Finset.map_map]

/-- First-discovery sampling induces the exact uniform `k`-subset law. -/
theorem firstDistinctSubset_fiber_card {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (s t : FixedSizeLabelSubset α k) :
    Nat.card {ω : FirstDistinctSpace α k // firstDistinctSubset hk ω.1 ω.2=s} =
      Nat.card {ω : FirstDistinctSpace α k // firstDistinctSubset hk ω.1 ω.2=t} := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq s.val t.val (s.property.trans t.property.symm)
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (firstDistinctJointRelabel k τ)
  intro ω
  change firstDistinctSubset hk ω.1 ω.2=s ↔
    firstDistinctSubset hk (τ ∘ ω.1) (ω.2.trans τ)=t
  simp only [Subtype.ext_iff,firstDistinctSubset_map]
  rw [←hτ]
  exact (Finset.map_injective τ.toEmbedding).eq_iff.symm

/-- The exact convex-hull count comparison, including repeated iid labels and
coincident configuration points. No general-position hypothesis is present. -/
theorem iid_hull_card_le_uniform_subsets {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : k ≤ Fintype.card α) (v : α → E) (z : E) :
    Fintype.card {x : Fin k → α // z∈convexHull ℝ (Set.range (v ∘ x))} *
        (Fintype.card α).choose k ≤
      (Fintype.card α)^k *
        Fintype.card {s : FixedSizeLabelSubset α k // z∈convexHull ℝ (v '' (s.val : Set α))} := by
  letI : Nonempty (Fin k ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let y : Fin k ↪ α := Classical.choice inferInstance
  letI : Nonempty (FixedSizeLabelSubset α k) := ⟨⟨Finset.univ.map y,by simp⟩⟩
  letI : Nonempty (Fin (Fintype.card α) ≃ α) := ⟨(Fintype.equivFin α).symm⟩
  have h := uniform_coupling_card_le
    (fun ω : FirstDistinctSpace α k => firstDistinctSubset hk ω.1 ω.2)
    (firstDistinctSubset_fiber_card hk)
    (fun x : Fin k → α => z∈convexHull ℝ (Set.range (v ∘ x)))
    (fun s : FixedSizeLabelSubset α k => z∈convexHull ℝ (v '' (s.val : Set α))) (by
      intro x π hx
      apply convexHull_mono ?_ hx
      rintro _ ⟨i,rfl⟩
      exact ⟨x i,firstDistinctSubset_contains_sample hk x π ⟨i,rfl⟩,rfl⟩)
  simpa only [Fintype.card_finset_len,Fintype.card_fun,Fintype.card_fin] using h

/-- The iid depth of every point is bounded by its uniform-subset depth.
This is the finite first-distinct coupling conclusion used in selection. -/
theorem iid_hull_fraction_le_uniform_subsets {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : k ≤ Fintype.card α) (v : α → E) (z : E) :
    (Fintype.card {x : Fin k → α // z∈convexHull ℝ (Set.range (v ∘ x))} : ℚ) /
        (Fintype.card α)^k ≤
      (Fintype.card {s : FixedSizeLabelSubset α k // z∈convexHull ℝ (v '' (s.val : Set α))} : ℚ) /
        (Fintype.card α).choose k := by
  letI : Nonempty (Fin k ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  letI : Nonempty (Fin k → α) := ⟨(Classical.choice inferInstance : Fin k ↪ α)⟩
  have hpow : 0<(Fintype.card α)^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using (Fintype.card_pos (α:=Fin k → α))
  have hchoose : 0<(Fintype.card α).choose k := Nat.choose_pos hk
  apply (div_le_div_iff₀ (by exact_mod_cast hpow) (by exact_mod_cast hchoose)).mpr
  have h := iid_hull_card_le_uniform_subsets hk v z
  rw [Nat.mul_comm ((Fintype.card α)^k)] at h
  exact_mod_cast h


/-- Convert the subtype count to the ordinary filtered powerset count. -/
theorem fixedSizeSubset_event_card {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (P : Finset α → Prop) :
    Fintype.card {s : FixedSizeLabelSubset α k // P s.val} =
      ((Finset.univ.powersetCard k).filter P).card := by
  let e : {s : FixedSizeLabelSubset α k // P s.val} ≃
      {s : Finset α // s∈(Finset.univ.powersetCard k).filter P} :=
    { toFun := fun s => ⟨s.val.val,by simp [s.val.property,s.property]⟩
      invFun := fun s => ⟨⟨s.val,by simpa using (Finset.mem_filter.mp s.property).1⟩,
        (Finset.mem_filter.mp s.property).2⟩
      left_inv := fun s => rfl
      right_inv := fun s => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- Explicit ordinary-subset form of the finite first-distinct domination. -/
theorem iid_hull_fraction_le_powersetCard {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : k ≤ Fintype.card α) (v : α → E) (z : E) :
    (Fintype.card {x : Fin k → α // z∈convexHull ℝ (Set.range (v ∘ x))} : ℚ) /
        (Fintype.card α)^k ≤
      (((Finset.univ.powersetCard k).filter
        (fun s : Finset α => z∈convexHull ℝ (v '' (s : Set α)))).card : ℚ) /
        (Fintype.card α).choose k := by
  have h := iid_hull_fraction_le_uniform_subsets hk v z
  rw [fixedSizeSubset_event_card k (fun s : Finset α => z∈convexHull ℝ (v '' (s : Set α)))] at h
  exact h

end AsymptoticSierksma
