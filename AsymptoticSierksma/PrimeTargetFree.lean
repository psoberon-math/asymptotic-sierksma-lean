module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

/-! Freeness of the explicit cyclic target: the join of boundaries of
p-vertex simplices. A simplex is a nonempty set of block/color vertices,
with a proper color subset in each block. -/

@[expose] public section
namespace AsymptoticSierksma
open scoped BigOperators

/-- A nonempty proper color subset cannot be invariant under a nonzero
translation when the number of colors is prime. -/
theorem prime_proper_subset_translation_free (p : ℕ) [Fact p.Prime]
    (S : Finset (ZMod p)) (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    (t : ZMod p) (h : ∀ x ∈ S, x+t ∈ S) : t = 0 := by
  classical
  by_contra ht
  obtain ⟨x,hx⟩ := hS
  have horbit (n : ℕ) : x+(n : ZMod p)*t ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih => convert h _ ih using 1 <;> push_cast <;> ring
  apply hproper
  apply Finset.eq_univ_of_forall
  intro y
  have he : x+(((y-x)/t).val : ZMod p)*t=y := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht]
    ring
  exact he ▸ horbit ((y-x)/t).val

/-- Explicit simplices of a finite join of p-simplex boundaries. -/
def PrimeTargetFace (p : ℕ) (B : Type*) [Fintype B] :=
  {s : Finset (B × ZMod p) // s.Nonempty ∧
    ∀ b, ∃ c : ZMod p, (b,c) ∉ s}

/-- Every nonempty target simplex has trivial cyclic stabilizer. This
proves the freeness required in the prime carry-support construction. -/
theorem prime_target_face_free (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B]
    (s : PrimeTargetFace p B) (t : ZMod p)
    (h : ∀ bc ∈ s.val, (bc.1,bc.2+t) ∈ s.val) : t = 0 := by
  classical
  obtain ⟨⟨b,c⟩,hc⟩ := s.property.1
  let S : Finset (ZMod p) := Finset.univ.filter (fun x => (b,x) ∈ s.val)
  apply prime_proper_subset_translation_free p S
  · exact ⟨c, by simp [S,hc]⟩
  · intro he
    obtain ⟨d,hd⟩ := s.property.2 b
    have hm : d ∈ S := he ▸ Finset.mem_univ d
    exact hd ((Finset.mem_filter.mp hm).2)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (b,x) (Finset.mem_filter.mp hx).2⟩

end AsymptoticSierksma
