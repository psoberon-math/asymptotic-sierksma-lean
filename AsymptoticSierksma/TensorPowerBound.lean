module
public import AsymptoticSierksma.TensorPowerRecurrence
public import AsymptoticSierksma.TensorBlockBound
public import AsymptoticSierksma.TensorIndex
public import AsymptoticSierksma.TensorPowerNilpotent
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The empty tensor power has its one-dimensional identity action. -/
theorem tensorMatrix_fin_zero {F α : Type*} [CommSemiring F] [DecidableEq α]
    (A : Matrix α α F) : tensorMatrix (ι := Fin 0) A = 1 := by
  classical
  ext i j
  simp [tensorMatrix, Matrix.one_apply, Subsingleton.elim i j]

/-- The compression of the empty tensor power is one-dimensional. -/
theorem tensorPower_compressionDimension_zero (F : Type*) [Field F]
    (a : ℕ) (ha : 0 < a) :
    compressionDimension a
      ((tensorMatrix (ι := Fin 0) (jordanActionMatrix F a)).toLin' - 1) = 1 := by
  rw [tensorMatrix_fin_zero, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]
  change compressionDimension a (0 : Module.End F ((Fin 0 → Fin a) → F)) = 1
  unfold compressionDimension
  rw [zero_pow (by omega), zero_pow (Nat.ne_of_gt ha)]
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot]
  simp

/-- Iterating the blockwise tensor estimate on the actual tensor matrices. -/
theorem tensorPower_lower_bound_of_blockwise (p a : ℕ) [Fact p.Prime]
    (ha : p = 2*a+1) (ha0 : 0 < a)
    (hblock : ∀ s ≤ p, p * min s (p-s) ≤
      4 * compressionDimension a
        (tensorDifference (shiftBy (ZMod p) a 1) (shiftBy (ZMod p) s 1)))
    (b : ℕ) :
    p^b ≤ 4^b * compressionDimension a
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1) := by
  have hnil (b : ℕ) :
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)^p=0 :=
    tensorPowerDifference_nilpotent (ZMod p) (Fin b) p a (by omega)
  have : Fact (2*a+1).Prime := ⟨by simpa only [← ha] using (Fact.out : p.Prime)⟩
  have : CharP (ZMod p) (2*a+1) := by simpa only [← ha] using (inferInstance : CharP (ZMod p) p)
  induction b with
  | zero => simp [tensorPower_compressionDimension_zero (ZMod p) a ha0]
  | succ b ih =>
    have hstep := tensor_lower_bound_of_blockwise a
      (by simpa only [← ha] using hblock)
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)
      (by simpa only [← ha] using hnil b)
    rw [← ha, tensorPower_compressionDimension_succ] at hstep
    calc
      p^(b+1) = p * p^b := by rw [pow_succ, mul_comm]
      _ ≤ p * (4^b * compressionDimension a
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) :=
        Nat.mul_le_mul_left p ih
      _ = 4^b * (p * compressionDimension a
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) := by ring
      _ ≤ 4^b * (4 * compressionDimension a
          ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = 4^(b+1) * compressionDimension a
          ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix (ZMod p) a)).toLin' - 1) := by
        rw [pow_succ]; ring

/-- The word-indexed compression dimension satisfies the quantitative bound
once the individual Jordan-block tensor calculation has been supplied. -/
theorem cyclicCompressionDimension_lower_bound_of_blockwise (p k : ℕ)
    [Fact p.Prime] (hp : 2 < p)
    (hblock : ∀ s ≤ p, p * min s (p-s) ≤
      4 * compressionDimension ((p-1)/2)
        (tensorDifference (shiftBy (ZMod p) ((p-1)/2) 1) (shiftBy (ZMod p) s 1))) :
    p^(2*k) ≤ 4^(2*k) * cyclicCompressionDimension p k := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have hb := tensorPower_lower_bound_of_blockwise p ((p-1)/2) ha (by omega) hblock (2*k)
  rw [cyclicCompressionDimension_tensorJordan p k hp]
  dsimp only [tensorJordanActionMatrix]
  rw [compressionDimension_tensorMatrix_reindex ((p-1)/2)
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2)))]
  exact hb

/-- The manuscript's quantitative estimate for the actual common
compression quotient of the polynomial word space. -/
theorem cyclicCompressionDimension_lower_bound (p k : ℕ)
    [Fact p.Prime] (hp : 2 < p) :
    p^(2*k) ≤ 4^(2*k) * cyclicCompressionDimension p k := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have : Fact (2*((p-1)/2)+1).Prime := ⟨by simpa only [← ha] using (Fact.out : p.Prime)⟩
  have : CharP (ZMod p) (2*((p-1)/2)+1) := by
    simpa only [← ha] using (inferInstance : CharP (ZMod p) p)
  apply cyclicCompressionDimension_lower_bound_of_blockwise p k hp
  intro s hs
  have h := tensor_block_lower_bound (ZMod p) ((p-1)/2) s (by omega)
  simpa only [← ha] using h

end AsymptoticSierksma
