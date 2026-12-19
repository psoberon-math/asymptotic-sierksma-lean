module
public import AsymptoticSierksma.Translation
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

@[simp] theorem pairing_zero_left (p : ℕ) (Q : PolyBox p) :
    pairing p 0 Q = 0 := by simp [pairing]

theorem pairing_add_left (p : ℕ) (P R Q : PolyBox p) :
    pairing p (P+R) Q = pairing p P Q + pairing p R Q := by
  classical
  simp only [pairing, evalBox_add, mul_add, add_mul, ite_add_zero, Finset.sum_add_distrib]

theorem pairing_smul_left (p : ℕ) (c : ZMod p) (P Q : PolyBox p) :
    pairing p (c • P) Q = c * pairing p P Q := by
  classical
  simp only [pairing, evalBox_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring

theorem pairing_comm (p : ℕ) (P Q : PolyBox p) :
    pairing p P Q = pairing p Q P := by
  classical
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring

/-- The left radical of the actual weighted ordered-residue pairing. -/
def pairingRadical (p : ℕ) : Submodule (ZMod p) (PolyBox p) where
  carrier := { P | ∀ Q, pairing p P Q = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ R
    rw [pairing_add_left, hP R, hQ R, add_zero]
  smul_mem' := by
    intro c P hP Q
    rw [pairing_smul_left, hP Q, mul_zero]

/-- An invariant radical is stable under the translation difference. -/
theorem pairingRadical_difference_mem (p : ℕ) [Fact p.Prime]
    (hinv : ∀ P Q : PolyBox p,
      pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q)
    (P : PolyBox p) (hP : P ∈ pairingRadical p) :
    (translateLinear p 1 - 1) P ∈ pairingRadical p := by
  have htrans : translateBox p 1 P ∈ pairingRadical p := by
    intro Q
    have heq : translateBox p 1 (translateBox p (-1) Q) = Q := by
      rw [translateBox_add, add_neg_cancel, translateBox_zero]
    rw [← heq, hinv]
    exact hP _
  exact (pairingRadical p).sub_mem htrans hP

/-- Nilpotence reduces nondegeneracy to testing nonzero translation-fixed polynomials.
Both premises are explicit identities to be proved for the actual pairing. -/
theorem pairing_nondegenerate_of_fixed_test (p : ℕ) [Fact p.Prime]
    (hinv : ∀ P Q : PolyBox p,
      pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q)
    (htest : ∀ P : PolyBox p, P ≠ 0 → translateBox p 1 P = P →
      ∃ Q : PolyBox p, pairing p P Q ≠ 0) :
    ∀ P : PolyBox p, (∀ Q : PolyBox p, pairing p P Q = 0) → P = 0 := by
  intro P hP
  by_contra hP0
  obtain ⟨W, hW, hW0, hTW⟩ := exists_nonzero_mem_ker_of_nilpotent
    (translateLinear p 1 - 1) (pairingRadical p)
    (pairingRadical_difference_mem p hinv) p P hP hP0
    (by rw [translation_difference_pow]; rfl)
  have hfix : translateBox p 1 W = W := by
    simpa only [LinearMap.sub_apply, translateLinear_apply,
      Module.End.one_apply, sub_eq_zero] using hTW
  obtain ⟨Q, hQ⟩ := htest W hW0 hfix
  exact hQ (hW Q)

end AsymptoticSierksma
