module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reflection within the part of the residue interval strictly above `x`. -/
def residueReflect (p : ℕ) (x y : Fin p) (h : x.val < y.val) : Fin p :=
  ⟨p + x.val - y.val, by omega⟩

theorem residueReflect_gt (p : ℕ) (x y : Fin p) (h : x.val < y.val) :
    x.val < (residueReflect p x y h).val := by
  simp only [residueReflect]
  omega

theorem residueReflect_cast (p : ℕ) [NeZero p] (x y : Fin p) (h : x.val < y.val) :
    (x.val : ZMod p) - (residueReflect p x y h).val = (y.val : ZMod p) := by
  simp only [residueReflect]
  rw [Nat.cast_sub (by omega : y.val ≤ p + x.val), Nat.cast_add, ZMod.natCast_self]
  ring

/-- The change of variables `t = x-y` on the strict upper residue triangle.
Residues `t` are represented in `[0,p)`, and the resulting inner range is
exactly `0 ≤ x < t`. -/
theorem residue_slice_sum {K : Type*} [AddCommMonoid K] (p : ℕ) [NeZero p]
    (f : ZMod p → ZMod p → K) :
    (∑ x : Fin p, ∑ y : Fin p, if x.val < y.val then f x.val y.val else 0) =
      ∑ t : Fin p, ∑ x ∈ Finset.range t.val, f (x : ZMod p) ((x : ZMod p) - t.val) := by
  classical
  have hx (x : Fin p) :
      (∑ y : Fin p, if x.val < y.val then f x.val y.val else 0) =
        ∑ t : Fin p, if x.val < t.val then f x.val ((x.val : ZMod p) - t.val) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun y hy => residueReflect p x y (Finset.mem_filter.mp hy).2)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact residueReflect_gt p x y (Finset.mem_filter.mp hy).2
    · intro y hy z hz heq
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only [residueReflect] at hv
      omega
    · intro t ht
      let y := residueReflect p x t (Finset.mem_filter.mp ht).2
      have hy : x.val < y.val := residueReflect_gt p x t (Finset.mem_filter.mp ht).2
      refine ⟨y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy, ?_⟩
      apply Fin.ext
      simp only [residueReflect, y]
      omega
    · intro y hy
      rw [residueReflect_cast]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < t.val then f (x : ZMod p) ((x : ZMod p) - t.val) else 0)]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range p).filter (fun x => x < t.val) = Finset.range t.val := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]

end AsymptoticSierksma
