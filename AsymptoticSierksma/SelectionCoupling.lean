module
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- `eraseDups` keeps the first occurrence of each label. -/
theorem firstDistinct_nodup {α : Type*} [DecidableEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · intro h
      have h' := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      simpa using h'
    · exact firstDistinct_nodup _
termination_by l.length
 decreasing_by simp_wf; exact List.length_filter_le _ _

theorem firstDistinct_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) :
    (l.map f).eraseDups = l.eraseDups.map f := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.map_cons,List.eraseDups_cons,List.eraseDups_cons,List.map_cons]
    congr 1
    have hfilter : (l.map f).filter (fun b => !b == f a) =
        (l.filter (fun b => !b == a)).map f := by
      simp only [List.filter_map]
      congr 2
      funext b
      simp [hf.eq_iff]
    rw [hfilter,firstDistinct_map f hf]
termination_by l.length
 decreasing_by simp_wf; exact List.length_filter_le _ _


theorem firstDistinct_length_le {α : Type*} [DecidableEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  rw [← List.toFinset_card_of_nodup (firstDistinct_nodup l)]
  have he : l.eraseDups.toFinset=l.toFinset := by ext a; simp
  rw [he]
  exact List.toFinset_card_le (l:=l)

/-- Complete the iid prefix by an independent uniformly ordered list of all
labels, keeping exactly the first occurrence of every label. Thus the tail is
a uniformly ordered list of labels not yet seen in the iid prefix. -/
def firstDistinctCompletion {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) : List α :=
  (List.ofFn x ++ List.ofFn π).eraseDups

theorem firstDistinctCompletion_nodup {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) :
    (firstDistinctCompletion x π).Nodup := firstDistinct_nodup _

theorem firstDistinctCompletion_length {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) :
    (firstDistinctCompletion x π).length=Fintype.card α := by
  rw [←List.toFinset_card_of_nodup (firstDistinctCompletion_nodup x π)]
  have he : (firstDistinctCompletion x π).toFinset=Finset.univ := by
    ext a
    simp only [List.mem_toFinset,firstDistinctCompletion,List.mem_eraseDups,List.mem_append,
      List.mem_ofFn,Finset.mem_univ,iff_true]
    exact Or.inr ⟨π.symm a,by simp⟩
  simp [he]

/-- The finite coupling outputs the first `k` distinct labels. -/
def firstDistinctLabels {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) : List α :=
  (firstDistinctCompletion x π).take k

theorem firstDistinctLabels_length {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) :
    (firstDistinctLabels k x π).length=k := by
  simp [firstDistinctLabels,firstDistinctCompletion_length,Nat.min_eq_left hk]

theorem firstDistinctLabels_contains_sample {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) (i : Fin k) :
    x i ∈ firstDistinctLabels k x π := by
  have hl : (List.ofFn x).eraseDups.length ≤ k := by
    simpa using firstDistinct_length_le (List.ofFn x)
  simp only [firstDistinctLabels,firstDistinctCompletion,List.eraseDups_append,List.take_append]
  rw [List.take_of_length_le hl]
  exact List.mem_append_left _ (by simp)

/-- The ordered output is an injection; repeats in the input are allowed. -/
def firstDistinctInjection {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) : Fin k ↪ α where
  toFun i := (firstDistinctLabels k x π).get (Fin.cast (firstDistinctLabels_length hk x π).symm i)
  inj' := by
    intro i j hij
    have h := List.Nodup.injective_get ((firstDistinctCompletion_nodup x π).take (i:=k)) hij
    exact Fin.ext (congrArg (fun z : Fin (firstDistinctLabels k x π).length => z.val) h)

theorem firstDistinctInjection_range {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) :
    Set.range x ⊆ Set.range (firstDistinctInjection hk x π) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (firstDistinctLabels_contains_sample x π i)
  refine ⟨Fin.cast (firstDistinctLabels_length hk x π) j,?_⟩
  simpa [firstDistinctInjection] using hj


theorem firstDistinct_of_nodup {α : Type*} [DecidableEq α] (l : List α) (h : l.Nodup) :
    l.eraseDups=l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons]
    have he : l.filter (fun b => !b == a)=l := by
      apply List.filter_eq_self.mpr
      intro b hb
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
      intro hba
      exact h.1 (hba ▸ hb)
    rw [he,ih h.2]

/-- Conditional on the iid prefix, the continuation is the random order with
already seen labels removed, retaining the exact order of first discoveries. -/
theorem firstDistinctCompletion_prefix_tail {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) :
    firstDistinctCompletion x π =
      (List.ofFn x).eraseDups ++ (List.ofFn π).removeAll (List.ofFn x) := by
  rw [firstDistinctCompletion,List.eraseDups_append]
  congr 1
  apply firstDistinct_of_nodup
  exact (List.nodup_ofFn.mpr π.injective).filter _

theorem firstDistinctLabels_map {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k → α) (π : Fin (Fintype.card α) ≃ α) (τ : Equiv.Perm α) :
    firstDistinctLabels k (τ ∘ x) (π.trans τ) = (firstDistinctLabels k x π).map τ := by
  unfold firstDistinctLabels firstDistinctCompletion
  rw [List.map_take,←firstDistinct_map τ τ.injective, List.map_append]
  congr 2
  · simp [List.map_ofFn,Function.comp_def]

theorem firstDistinctInjection_map {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (x : Fin k → α)
    (π : Fin (Fintype.card α) ≃ α) (τ : Equiv.Perm α) :
    firstDistinctInjection hk (τ ∘ x) (π.trans τ) =
      (firstDistinctInjection hk x π).trans τ.toEmbedding := by
  ext i
  change (firstDistinctLabels k (τ ∘ x) (π.trans τ)).get _ =
    τ ((firstDistinctLabels k x π).get _)
  simp only [List.get_eq_getElem,firstDistinctLabels_map,List.getElem_map]
  rfl

end AsymptoticSierksma
