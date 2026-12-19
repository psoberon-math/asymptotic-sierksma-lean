module

public import AsymptoticSierksma.PowerSums

@[expose] public section

open scoped BigOperators
open Fin.NatCast
namespace AsymptoticSierksma

/-- Changing from residue representatives to the prime field in a finite sum. -/
theorem sum_fin_eq_sum_zmod (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) :
    (∑ i : Fin p, f (i.val : ZMod p)) = ∑ x : ZMod p, f x := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (∑ i : Fin (n + 1), f (↑i.val : Fin (n + 1))) = ∑ x, f x
      simp only [Fin.cast_val_eq_self]
      rfl

/-- Adding one modulo `p` rotates the representatives used in the ordered sum. -/
theorem finRotate_cast (p : ℕ) [NeZero p] (i : Fin p) :
    ((finRotate p i).val : ZMod p) = (i.val : ZMod p) + 1 := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change ((↑(finRotate (n + 1) i).val : Fin (n + 1))) = (↑i.val : Fin (n + 1)) + 1
      simp only [Fin.cast_val_eq_self, finRotate_apply]


/-- The weighted pair sum is independent of a one-step cyclic change of cut.
This is the actual fixed-degree pairing, before choosing polynomial coordinates
for the translation operator. -/
theorem pairing_cut_invariance (p : ℕ) [Fact p.Prime] (P Q : PolyBox p) :
    (∑ x : Fin p, ∑ y : Fin p,
      if x.val < y.val then
        ((x.val : ZMod p) - y.val + 1) *
          evalBox p P (x.val + 1) (y.val + 1) *
          evalBox p Q (x.val + 1) (y.val + 1)
      else 0) = pairing p P Q := by
  let f : Fin p → Fin p → ZMod p := fun x y =>
    ((x.val : ZMod p) - y.val + 1) * evalBox p P x.val y.val * evalBox p Q x.val y.val
  have hcol (y : Fin p) : (∑ x, f x y) = 0 := by
    simp only [f]
    rw [sum_fin_eq_sum_zmod p (fun x => (x - y.val + 1) * evalBox p P x y.val * evalBox p Q x y.val)]
    exact pairing_sum_first_color p P Q y.val
  have hrow (x : Fin p) : (∑ y, f x y) = 0 := by
    simp only [f]
    rw [sum_fin_eq_sum_zmod p (fun y => (x.val - y + 1) * evalBox p P x.val y * evalBox p Q x.val y)]
    exact pairing_sum_second_color p P Q x.val
  have hrot : (∑ x, ∑ y, if x < y then f (finRotate p x) (finRotate p y) else 0) =
      ∑ x, ∑ y, if x < y then f x y else 0 := by
    cases p with
    | zero => exact (Nat.not_prime_zero (Fact.out : Nat.Prime 0)).elim
    | succ n => exact ordered_pair_sum_rotate n f (by rw [hrow, hcol])
  calc
    _ = ∑ x, ∑ y, if x < y then f (finRotate p x) (finRotate p y) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      simp only [f, finRotate_cast, Fin.lt_def]
      split_ifs <;> ring
    _ = pairing p P Q := hrot

end AsymptoticSierksma
