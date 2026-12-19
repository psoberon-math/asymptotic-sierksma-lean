module
public import AsymptoticSierksma.SelectionCoupling
public import AsymptoticSierksma.SelectionFiniteCounting
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- Finite independent randomness: an iid prefix and a uniformly random full
ordering of the labels. The order is only used for labels not yet discovered. -/
abbrev FirstDistinctSpace (α : Type*) [Fintype α] (k : ℕ) :=
  (Fin k → α) × (Fin (Fintype.card α) ≃ α)

def firstDistinctJointRelabel {α : Type*} [Fintype α] (k : ℕ) (τ : Equiv.Perm α) :
    FirstDistinctSpace α k ≃ FirstDistinctSpace α k where
  toFun ω := (τ ∘ ω.1,ω.2.trans τ)
  invFun ω := (τ.symm ∘ ω.1,ω.2.trans τ.symm)
  left_inv ω := by
    apply Prod.ext
    · funext i; simp
    · ext i; simp
  right_inv ω := by
    apply Prod.ext
    · funext i; simp
    · ext i; simp

/-- All ordered `k`-tuples of distinct labels have equally many preimages under
the first-distinct coupling. This proves its exact without-replacement law. -/
theorem firstDistinctInjection_fiber_card {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (y z : Fin k ↪ α) :
    Nat.card {ω : FirstDistinctSpace α k // firstDistinctInjection hk ω.1 ω.2=y} =
      Nat.card {ω : FirstDistinctSpace α k // firstDistinctInjection hk ω.1 ω.2=z} := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair y z y.injective z.injective
  have hτ' : y.trans τ.toEmbedding=z := by ext i; exact hτ i
  let e := firstDistinctJointRelabel k τ
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro ω
  change firstDistinctInjection hk ω.1 ω.2=y ↔
    firstDistinctInjection hk (τ ∘ ω.1) (ω.2.trans τ)=z
  rw [firstDistinctInjection_map,←hτ']
  constructor
  · intro h; rw [h]
  · intro h
    ext i
    exact τ.injective (congrArg (fun a : Fin k ↪ α => a i) h)

/-- Exact uniform marginal identity for every event in ordered distinct labels. -/
theorem firstDistinctInjection_uniform {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (P : (Fin k ↪ α) → Prop) :
    Fintype.card {ω : FirstDistinctSpace α k // P (firstDistinctInjection hk ω.1 ω.2)} *
        Fintype.card (Fin k ↪ α) =
      Fintype.card {y : Fin k ↪ α // P y} * Fintype.card (FirstDistinctSpace α k) := by
  letI : Nonempty (Fin k ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  exact uniform_fiber_event_card
    (fun ω : FirstDistinctSpace α k => firstDistinctInjection hk ω.1 ω.2)
    (firstDistinctInjection_fiber_card hk) P

/-- Every increasing event of the set of sampled labels is at least as likely
for a uniform distinct sample as for iid sampling. The proof uses the explicit
first-distinct coupling, so input repetitions cause no error term. -/
theorem iid_event_card_le_distinct {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) (P : (Fin k → α) → Prop)
    (Q : (Fin k ↪ α) → Prop)
    (hPQ : ∀(x : Fin k → α) (y : Fin k ↪ α),Set.range x ⊆ Set.range y → P x → Q y) :
    Fintype.card {x : Fin k → α // P x} * Fintype.card (Fin k ↪ α) ≤
      Fintype.card (Fin k → α) * Fintype.card {y : Fin k ↪ α // Q y} := by
  letI : Nonempty (Fin k ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  letI : Nonempty (Fin (Fintype.card α) ≃ α) := ⟨(Fintype.equivFin α).symm⟩
  exact uniform_coupling_card_le
    (fun ω : FirstDistinctSpace α k => firstDistinctInjection hk ω.1 ω.2)
    (firstDistinctInjection_fiber_card hk) P Q
    (fun x π hx => hPQ x _ (firstDistinctInjection_range hk x π) hx)

/-- The iid convex-hull probability is no larger than the uniform ordered
without-replacement convex-hull probability, for any indexed configuration. -/
theorem iid_hull_card_le_distinct {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : k ≤ Fintype.card α) (v : α → E) (z : E) :
    Fintype.card {x : Fin k → α // z∈convexHull ℝ (Set.range (v ∘ x))} *
        Fintype.card (Fin k ↪ α) ≤
      Fintype.card (Fin k → α) *
        Fintype.card {y : Fin k ↪ α // z∈convexHull ℝ (Set.range (v ∘ y))} := by
  apply iid_event_card_le_distinct hk
  intro x y hxy hz
  apply convexHull_mono ?_ hz
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hxy ⟨i,rfl⟩
  exact ⟨j,congrArg v hj⟩

end AsymptoticSierksma
