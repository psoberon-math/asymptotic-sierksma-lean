module

public import AsymptoticSierksma.SupportRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-! Exact finite double counting for independent translations of colors. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {X I : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype I]

/-- The number of expanded word terms meeting the actual support after a shift. -/
def shiftedHitCount (word : I → X) (support : Finset X) (t : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => word i + t ∈ support).card

/-- A fixed word meets a support set exactly once for each member of that set
as the independent translation ranges over all color assignments. -/
theorem shift_hit_fiber_card (w : X) (support : Finset X) :
    (Finset.univ.filter fun t => w+t ∈ support).card = support.card := by
  classical
  apply Finset.card_bij (fun t _ => w+t)
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t ht s hs hts
    exact add_left_cancel hts
  · intro x hx
    refine ⟨x-w, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx
    · abel

/-- The finite double count is exact; no independence or probability premise
is assumed. Repeated words in the family are counted with their multiplicity. -/
theorem shiftedHitCount_sum (word : I → X) (support : Finset X) :
    (∑ t : X, shiftedHitCount word support t) = Fintype.card I * support.card := by
  classical
  unfold shiftedHitCount
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hf (i : I) : (∑ t : X, if word i+t ∈ support then 1 else 0) = support.card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact shift_hit_fiber_card (word i) support
  simp_rw [hf]
  simp

/-- A support requirement holding for every independent translation implies
this denominator-free counting inequality. -/
theorem shiftedHitCount_lower_bound (word : I → X) (support : Finset X) (L : ℕ)
    (hL : ∀ t, L ≤ shiftedHitCount word support t) :
    Fintype.card X * L ≤ Fintype.card I * support.card := by
  calc
    Fintype.card X * L = ∑ _t : X, L := by simp
    _ ≤ ∑ t : X, shiftedHitCount word support t := Finset.sum_le_sum (fun t _ => hL t)
    _ = _ := shiftedHitCount_sum word support

/-- The same exact finite counting argument accepts a rational rank bound. -/
theorem shiftedHitCount_lower_bound_rat (word : I → X) (support : Finset X) (L : ℚ)
    (hL : ∀ t, L ≤ (shiftedHitCount word support t : ℚ)) :
    (Fintype.card X : ℚ) * L ≤ (Fintype.card I : ℚ) * support.card := by
  calc
    (Fintype.card X : ℚ) * L = ∑ _t : X, L := by simp
    _ ≤ ∑ t : X, (shiftedHitCount word support t : ℚ) := Finset.sum_le_sum (fun t _ => hL t)
    _ = _ := by exact_mod_cast shiftedHitCount_sum word support

/-- Independent color translations at `N` nonroot positions give exactly
`|G|^N` shifts. The root is absent from this shift space and stays fixed. -/
theorem independent_shift_count (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) (word : I → (Fin N → G)) (support : Finset (Fin N → G)) (L : ℚ)
    (hL : ∀ t, L ≤ (shiftedHitCount word support t : ℚ)) :
    (Fintype.card G : ℚ)^N * L ≤ (Fintype.card I : ℚ) * support.card := by
  simpa using shiftedHitCount_lower_bound_rat word support L hL

/-- A coefficient expansion supported on successful shifted words has no
more supported terms than the corresponding hit count. -/
theorem coefficientSupport_card_le_shiftedHitCount
    {F : Type*} [Field F] (word : I → X) (support : Finset X)
    (t : X) (c : I → F)
    (hsupport : ∀ i, c i ≠ 0 → word i+t ∈ support) :
    (coefficientSupport c).card ≤ shiftedHitCount word support t := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [coefficientSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsupport i hi⟩

/-- The finite counting step for a family of evaluated cochain expansions.
The support premise refers to actual shifted words, and the scalar-identity
premise can be supplied by a genuine coboundary calculation. -/
theorem evaluated_shift_count_bound {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (terms : I → V)
    (hterms : ∀ i, (E (terms i)).rank ≤ 1)
    (word : I → X) (support : Finset X) (c : X → I → F) (η : X → F)
    (hη : ∀ t, η t ≠ 0)
    (hvalue : ∀ t, E (∑ i, c t i • terms i) = η t • 1)
    (hsupport : ∀ t i, c t i ≠ 0 → word i+t ∈ support) :
    Fintype.card X * n ≤ Fintype.card I * support.card := by
  apply shiftedHitCount_lower_bound word support n
  intro t
  exact (support_card_ge_of_scalar_identity n E terms (c t) hterms (η t) (hη t)
    (hvalue t)).trans
    (coefficientSupport_card_le_shiftedHitCount word support t (c t) (hsupport t))

end AsymptoticSierksma
