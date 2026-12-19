module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace AsymptoticSierksma

def shortFusionWeight (a s : ℕ) : ℕ :=
  ∑ i ∈ range s, min (a - s + 1 + 2 * i) (a + s - 2 * i)

lemma shortFusionWeight_zero (a : ℕ) : shortFusionWeight a 0 = 0 := by
  simp [shortFusionWeight]

lemma shortFusionWeight_one (a : ℕ) (ha : 1 ≤ a) : shortFusionWeight a 1 = a := by
  simp [shortFusionWeight]
  omega

lemma shortFusionWeight_step (a s : ℕ) (hs : s + 2 ≤ a) :
    shortFusionWeight a (s + 2) = shortFusionWeight a s + (2 * a - 2 * s - 1) := by
  unfold shortFusionWeight
  rw [sum_range_succ', sum_range_succ]
  have hmid :
      (∑ i ∈ range s, min (a - (s + 2) + 1 + 2 * (i + 1))
        (a + (s + 2) - 2 * (i + 1))) =
      ∑ i ∈ range s, min (a - s + 1 + 2 * i) (a + s - 2 * i) := by
    apply sum_congr rfl
    intro i hi
    congr 1 <;> omega
  rw [hmid]
  have he : min (a - (s + 2) + 1 + 2 * (s + 1))
        (a + (s + 2) - 2 * (s + 1)) +
      min (a - (s + 2) + 1 + 2 * 0) (a + (s + 2) - 2 * 0) =
      2 * a - 2 * s - 1 := by omega
  omega

lemma shortFusionWeight_exact (a s : ℕ) (hs : s ≤ a) :
    2 * shortFusionWeight a s = s * (2 * a + 1 - s) := by
  induction s using Nat.twoStepInduction with
  | zero => simp [shortFusionWeight_zero]
  | one => rw [shortFusionWeight_one a hs]; omega
  | more s ih0 ih1 =>
    rw [shortFusionWeight_step a s hs]
    have h0 := ih0 (by omega)
    have ha : s ≤ a := by omega
    have h1 : 2 * a - 2 * s - 1 + (2 * s + 1) = 2 * a := by omega
    have h2 : 2 * a + 1 - s + s = 2 * a + 1 := by omega
    have h3 : 2 * a + 1 - (s + 2) + (s + 2) = 2 * a + 1 := by omega
    nlinarith

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Dimension of ker(T^(a+1))/im(T^a) on a size-s nilpotent Jordan block,
expressed arithmetically. The linear algebra interpretation is not asserted here. -/
def blockKernelQuotientCount (a s : ℕ) : ℕ := min s (a + 1) - (s - a)

lemma blockKernelQuotientCount_eq (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    blockKernelQuotientCount a s = min s (2 * a + 1 - s) := by
  unfold blockKernelQuotientCount
  omega

/-- The sum of the block weights in the stable Clebsch-Gordan list for a block
of size `a` tensored with a block of size `s`. Reflection at `2*a+1` preserves
the weight, so the shorter list is enough for this numerical definition. -/
def fusionWeight (a s : ℕ) : ℕ :=
  shortFusionWeight a (min s (2 * a + 1 - s))

lemma fusionWeight_exact (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    2 * fusionWeight a s = s * (2 * a + 1 - s) := by
  unfold fusionWeight
  have ht : min s (2 * a + 1 - s) ≤ a := by omega
  rw [shortFusionWeight_exact a _ ht]
  have hp : 2 * a + 1 - s + s = 2 * a + 1 := by omega
  by_cases h : s ≤ 2 * a + 1 - s
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    have hsub : 2 * a + 1 - (2 * a + 1 - s) = s := by omega
    rw [hsub, mul_comm]

lemma fusionWeight_expansion (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    (2 * a + 1) * min s (2 * a + 1 - s) ≤ 4 * fusionWeight a s := by
  have ht : min s (2 * a + 1 - s) ≤ a := by omega
  have he := shortFusionWeight_exact a (min s (2 * a + 1 - s)) ht
  have hp : 2 * a + 1 - min s (2 * a + 1 - s) ≥ a + 1 := by omega
  have hpos : min s (2 * a + 1 - s) ≥ 0 := Nat.zero_le _
  unfold fusionWeight
  nlinarith

/-- Purely numerical weighted-block induction. The hypotheses are an explicit
recurrence for block multiplicities, not a representation-theoretic theorem. -/
theorem blockMultiplicity_bound (a : ℕ)
    (counts : ℕ → Fin (2 * a + 2) → ℕ)
    (hzero : (∑ s, counts 0 s * min s.val (2 * a + 1 - s.val)) = 1)
    (hstep : ∀ b,
      (∑ s, counts (b + 1) s * min s.val (2 * a + 1 - s.val)) =
      ∑ s, counts b s * fusionWeight a s.val) (b : ℕ) :
    (2 * a + 1)^b ≤ 4^b * ∑ s, counts b s * min s.val (2 * a + 1 - s.val) := by
  induction b with
  | zero => simp [hzero]
  | succ b ih =>
    have hlocal : (2 * a + 1) *
        (∑ s, counts b s * min s.val (2 * a + 1 - s.val)) ≤
        4 * ∑ s, counts b s * fusionWeight a s.val := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro s hs
      have hf := fusionWeight_expansion a s.val (by omega)
      nlinarith
    rw [pow_succ, pow_succ, hstep]
    calc
      _ ≤ (4^b * ∑ s, counts b s * min s.val (2 * a + 1 - s.val)) *
          (2 * a + 1) := Nat.mul_le_mul_right _ ih
      _ = 4^b * ((2 * a + 1) *
          ∑ s, counts b s * min s.val (2 * a + 1 - s.val)) := by ring
      _ ≤ 4^b * (4 * ∑ s, counts b s * fusionWeight a s.val) :=
        Nat.mul_le_mul_left _ hlocal
      _ = _ := by ring

end AsymptoticSierksma
