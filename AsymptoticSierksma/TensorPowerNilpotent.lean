module

public import AsymptoticSierksma.TensorPowerRecurrence
public import AsymptoticSierksma.TensorDecomposition

/-! Prime-order nilpotence of every actual tensor-power Jordan difference. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

theorem tensorMatrix_pow_eq {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Matrix α α F) (m : ℕ) :
    tensorMatrix (ι := ι) (A^m) = (tensorMatrix (ι := ι) A)^m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, tensorMatrix_one]
  | succ m ih => rw [pow_succ, tensorMatrix_mul, ih, pow_succ]

theorem jordanActionMatrix_pow_prime (F : Type*) [Field F] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    (jordanActionMatrix F a)^p = 1 := by
  have h : (shiftBy F a 1 + 1)^p = 1 := by
    simpa only [add_comm] using
      nilpotent_one_add_pow p (shiftBy F a 1) (shift_nilpotent F a p ha)
  change (LinearMap.toMatrixAlgEquiv' (shiftBy F a 1 + 1))^p = 1
  rw [← map_pow, h, map_one]

theorem tensorJordanMatrix_pow_prime (F ι : Type*) [Field F]
    [Fintype ι] [DecidableEq ι] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    (tensorMatrix (ι := ι) (jordanActionMatrix F a))^p = 1 := by
  rw [← tensorMatrix_pow_eq, jordanActionMatrix_pow_prime F p a ha, tensorMatrix_one]

/-- No tensor decomposition is assumed here: the actual tensor-product
matrix has prime order, hence its first difference has pth power zero. -/
theorem tensorPowerDifference_nilpotent (F ι : Type*) [Field F]
    [Fintype ι] [DecidableEq ι] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    ((tensorMatrix (ι := ι) (jordanActionMatrix F a)).toLin' - 1)^p = 0 := by
  nontriviality ((ι → Fin a) → F)
  have hp0 : (p : Module.End F ((ι → Fin a) → F)) = 0 := by
    apply LinearMap.ext
    intro v
    funext f
    change p • v f = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  let : CharP (Module.End F ((ι → Fin a) → F)) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [sub_pow_char_of_commute p (Commute.one_right _),
    ← Matrix.toLin'_pow, tensorJordanMatrix_pow_prime F ι p a ha,
    Matrix.toLin'_one, one_pow]
  simp only [Module.End.one_eq_id, sub_self]

end AsymptoticSierksma
