module

public import AsymptoticSierksma.StaircaseCount
public import Mathlib.Data.List.OfFn

/-! The usual shuffle orientation: one sign change for each inversion of
factor labels. Adjacent unequal steps have opposite orientations. -/

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [LinearOrder I]

/-- The inversion number of a factor-label word, including repeated labels. -/
def staircaseInversions : List I → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + staircaseInversions l

/-- The orientation of a shuffle relative to the ordered product orientation. -/
def staircaseListSign (l : List I) : ℤ := (-1)^staircaseInversions l

theorem staircaseListSign_cons (a : I) (l : List I) :
    staircaseListSign (a :: l) =
      (-1)^(l.countP (fun b => decide (b<a))) * staircaseListSign l := by
  simp [staircaseListSign, staircaseInversions, pow_add]

/-- Swapping two consecutive different factors reverses the orientation. -/
theorem staircaseListSign_swap (pre post : List I) (a b : I) (hab : a ≠ b) :
    staircaseListSign (pre ++ a :: b :: post) =
      -staircaseListSign (pre ++ b :: a :: post) := by
  induction pre with
  | nil =>
    rcases lt_or_gt_of_ne hab with h | h
    · simp [staircaseListSign, staircaseInversions,
        h, not_lt_of_gt h, pow_add]
      ring
    · simp [staircaseListSign, staircaseInversions,
        h, not_lt_of_gt h, pow_add]
      ring
  | cons c pre ih =>
    simp only [List.cons_append, staircaseListSign_cons, ih, mul_neg]
    congr 2
    simp only [List.countP_append, List.countP_cons]
    congr 1
    omega

/-- Inserting a factor step creates exactly the inversions on either side of it. -/
theorem staircaseListSign_insert (pre post : List I) (a : I) :
    staircaseListSign (pre ++ a :: post) =
      (-1)^((pre.countP (fun b => decide (a<b))) +
        post.countP (fun b => decide (b<a))) * staircaseListSign (pre ++ post) := by
  induction pre with
  | nil => simp [staircaseListSign_cons]
  | cons b pre ih =>
    simp only [List.cons_append, staircaseListSign_cons, List.countP_append,
      List.countP_cons, ih, pow_add]
    ring

theorem staircase_count_trichotomy (l : List I) (a : I) :
    l.length = l.countP (fun b => decide (b<a)) + l.count a +
      l.countP (fun b => decide (a<b)) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases lt_trichotomy b a with h | h | h
    · simp [List.countP_cons, List.count_cons, h, not_lt_of_gt h, ne_of_lt h, ih]
      omega
    · subst b
      simp [List.countP_cons, List.count_cons, ih]
      omega
    · simp [List.countP_cons, List.count_cons, h, not_lt_of_gt h, ne_of_gt h, ih]
      omega

/-- The surviving face has exactly the Koszul sign of the product boundary.
The factor boundary index is the number of preceding occurrences of that factor. -/
theorem staircaseListSign_boundary (pre post : List I) (a : I) :
    staircaseListSign (pre ++ a :: post) * (-1 : ℤ)^pre.length =
      (-1)^((pre ++ a :: post).countP (fun b => decide (b<a)) + pre.count a) *
        staircaseListSign (pre ++ post) := by
  rw [staircaseListSign_insert, staircase_count_trichotomy pre a]
  simp only [List.countP_append, List.countP_cons, lt_self_iff_false, decide_false,
    Bool.false_eq_true, ite_false, add_zero, pow_add]
  have hs : (-1 : ℤ)^(pre.countP (fun b => decide (a<b))) *
      (-1 : ℤ)^(pre.countP (fun b => decide (a<b))) = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  linear_combination
    ((-1 : ℤ)^(pre.countP (fun b => decide (b<a))) *
      (-1 : ℤ)^(post.countP (fun b => decide (b<a))) *
      (-1 : ℤ)^(pre.count a) * staircaseListSign (pre ++ post)) * hs

theorem staircaseListSign_ne_zero (l : List I) : staircaseListSign l ≠ 0 := by
  exact pow_ne_zero _ (by norm_num)

theorem staircaseListSign_sq (l : List I) : staircaseListSign l ^ 2 = 1 := by
  unfold staircaseListSign
  rw [← pow_mul, Nat.mul_comm (staircaseInversions l) 2, pow_mul]
  norm_num

variable [Fintype I]

/-- The sign assigned to an actual full staircase path. -/
def staircaseSign {n : I → ℕ} (w : StaircaseWord n) : ℤ :=
  staircaseListSign (List.ofFn w.val)

theorem staircaseSign_ne_zero {n : I → ℕ} (w : StaircaseWord n) :
    staircaseSign w ≠ 0 := staircaseListSign_ne_zero _

theorem staircaseSign_sq {n : I → ℕ} (w : StaircaseWord n) :
    staircaseSign w ^ 2 = 1 := staircaseListSign_sq _

end AsymptoticSierksma
