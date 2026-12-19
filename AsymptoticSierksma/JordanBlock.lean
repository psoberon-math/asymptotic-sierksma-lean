module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic
@[expose] public section

open Module
namespace AsymptoticSierksma
variable (F : Type*) [Field F]

/-- Vectors supported on the first `n` coordinates of a size-`s` block. -/
def prefixSubspace (s n : ℕ) : Submodule F (Fin s → F) where
  carrier := {f | ∀ i, n ≤ i.val → f i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; simp [hf i hi, hg i hi]
  smul_mem' := by intro c f hf i hi; simp [hf i hi]

/-- Explicit coordinates on a prefix subspace. -/
def prefixEquiv (s n : ℕ) : prefixSubspace F s n ≃ₗ[F] (Fin (min s n) → F) where
  toFun f i := f.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
  invFun g := ⟨fun i => if h : i.val < min s n then g ⟨i.val,h⟩ else 0, by
    intro i hi
    dsimp
    rw [dite_eq_right (by omega)]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp
    split_ifs with hi
    · rfl
    · symm; apply f.property i; omega
  right_inv g := by
    funext i
    dsimp
    simp [i.isLt]
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl

lemma finrank_prefixSubspace (s n : ℕ) :
    finrank F (prefixSubspace F s n) = min s n := by
  rw [(prefixEquiv F s n).finrank_eq]
  simp

/-- The `n`th power of the descending nilpotent shift on `s` coordinates. -/
def shiftBy (s n : ℕ) : Module.End F (Fin s → F) where
  toFun f i := if h : i.val + n < s then f ⟨i.val + n, h⟩ else 0
  map_add' f g := by ext i; dsimp; split_ifs <;> simp
  map_smul' c f := by ext i; dsimp; split_ifs <;> simp

lemma ker_shiftBy (s n : ℕ) : LinearMap.ker (shiftBy F s n) = prefixSubspace F s n := by
  ext f
  constructor
  · intro hf i hi
    have hidx : i.val - n < s := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    have hsum : i.val - n + n = i.val := Nat.sub_add_cancel hi
    have hv := congrFun hf ⟨i.val - n, hidx⟩
    change (if h : i.val - n + n < s then f ⟨i.val-n+n,h⟩ else 0) = 0 at hv
    simpa [hsum, i.isLt] using hv
  · intro hf
    ext i
    change (if h : i.val + n < s then f ⟨i.val+n,h⟩ else 0) = 0
    split_ifs with hi
    · apply hf
      change n ≤ i.val + n
      omega
    · rfl

lemma range_shiftBy (s n : ℕ) : LinearMap.range (shiftBy F s n) = prefixSubspace F s (s-n) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩ i hi
    change (if h : i.val + n < s then g ⟨i.val+n,h⟩ else 0) = 0
    rw [dite_eq_right (by omega)]
  · intro hf
    let g : Fin s → F := fun j => if n ≤ j.val then
      f ⟨j.val-n, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0
    refine ⟨g, ?_⟩
    ext i
    change (if h : i.val + n < s then g ⟨i.val+n,h⟩ else 0) = f i
    split_ifs with hi
    · simp [g]
    · symm; apply hf i; omega

lemma shiftBy_zero (s : ℕ) : shiftBy F s 0 = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  simp [shiftBy]

lemma shiftBy_add (s n m : ℕ) : shiftBy F s (n+m) = shiftBy F s n * shiftBy F s m := by
  apply LinearMap.ext
  intro f
  funext i
  change (if h : i.val+(n+m)<s then f ⟨i.val+(n+m),h⟩ else 0) =
    (if h : i.val+n<s then
      (if h' : i.val+n+m<s then f ⟨i.val+n+m,h'⟩ else 0) else 0)
  simp only [Nat.add_assoc]
  by_cases h : i.val + (n + m) < s
  · have hi : i.val + n < s := by omega
    simp [h, hi]
  · by_cases hi : i.val + n < s <;> simp [h, hi]

lemma shiftBy_eq_zero (s n : ℕ) (hs : s ≤ n) : shiftBy F s n = 0 := by
  apply LinearMap.ext
  intro f
  funext i
  change (if h : i.val+n < s then f ⟨i.val+n,h⟩ else 0) = 0
  rw [dite_eq_right (by omega)]

lemma shiftBy_pow (s n : ℕ) : (shiftBy F s 1)^n = shiftBy F s n := by
  induction n with
  | zero => simpa using (shiftBy_zero F s).symm
  | succ n ih => rw [pow_succ, ih, ←shiftBy_add]

lemma shift_nilpotent (s n : ℕ) (hs : s ≤ n) : (shiftBy F s 1)^n = 0 := by
  rw [shiftBy_pow, shiftBy_eq_zero F s n hs]

lemma finrank_ker_shift (s n : ℕ) :
    finrank F (LinearMap.ker ((shiftBy F s 1)^n)) = min s n := by
  rw [shiftBy_pow, ker_shiftBy, finrank_prefixSubspace]

lemma finrank_range_shift (s n : ℕ) :
    finrank F (LinearMap.range ((shiftBy F s 1)^n)) = s-n := by
  rw [shiftBy_pow, range_shiftBy, finrank_prefixSubspace, min_eq_right (Nat.sub_le _ _)]

/-- The kernel/image subquotient on an actual size-`s` nilpotent Jordan block
has dimension `min(s,p-s)` when `p=2*a+1`. No prime or characteristic
hypothesis is needed for this single-block linear algebra statement. -/
theorem finrank_block_subquotient (a s : ℕ) (hs : s ≤ 2 * a + 1) :
    finrank F ((LinearMap.ker ((shiftBy F s 1)^(a+1))) ⧸
      (LinearMap.range ((shiftBy F s 1)^a)).comap
        (LinearMap.ker ((shiftBy F s 1)^(a+1))).subtype) =
      min s (2 * a + 1 - s) := by
  have hUK : LinearMap.range ((shiftBy F s 1)^a) ≤
      LinearMap.ker ((shiftBy F s 1)^(a+1)) := by
    rw [shiftBy_pow, shiftBy_pow, range_shiftBy, ker_shiftBy]
    intro f hf i hi
    apply hf i
    omega
  rw [Submodule.finrank_quotient,
    (Submodule.comapSubtypeEquivOfLe hUK).finrank_eq,
    finrank_ker_shift, finrank_range_shift]
  omega

end AsymptoticSierksma
