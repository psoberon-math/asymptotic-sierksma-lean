module
public import AsymptoticSierksma.Nondegenerate
public import AsymptoticSierksma.WordTranslation

@[expose] public section
noncomputable section
open scoped BigOperators
open Matrix
namespace AsymptoticSierksma

/-- Cut invariance for arbitrary simultaneous residue shifts. -/
theorem pairing_translate_all (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ZMod p) (P Q : PolyBox p) :
    pairing p (translateBox p c P) (translateBox p c Q) = pairing p P Q := by
  have hn (n : ℕ) :
      pairing p (translateBox p (n : ZMod p) P) (translateBox p (n : ZMod p) Q) =
        pairing p P Q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ZMod p), ← translateBox_add, ← translateBox_add]
      rw [pairing_translate p hp, ih]
  simpa using hn c.val

/-- Translation of both variables in the ordinary bivariate coefficient basis. -/
def pairTranslationMatrix (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  (translateLinear p c).toMatrix'

theorem pairTranslationMatrix_apply (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (e f : Fin ((p-1)/2) × Fin ((p-1)/2)) :
    pairTranslationMatrix p c e f =
      (shiftCoeffs ((p-1)/2) c).toMatrix' e.1 f.1 *
        (shiftCoeffs ((p-1)/2) c).toMatrix' e.2 f.2 := by
  simp only [pairTranslationMatrix, LinearMap.toMatrix'_apply,
    translateLinear_apply, translateBox]
  have hinner (i : Fin ((p-1)/2)) :
      (fun j : Fin ((p-1)/2) => (Pi.single f (1 : ZMod p) : (Fin ((p-1)/2) × Fin ((p-1)/2)) → ZMod p) (i,j)) =
        ((Pi.single f.1 (1 : ZMod p) : Fin ((p-1)/2) → ZMod p) i) • (Pi.single f.2 (1 : ZMod p) : Fin ((p-1)/2) → ZMod p) := by
    obtain ⟨f₁, f₂⟩ := f
    funext j
    simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp_rw [hinner, map_smul, Pi.smul_apply, smul_eq_mul]
  have houter :
      (fun i : Fin ((p-1)/2) => (Pi.single f.1 (1 : ZMod p) : Fin ((p-1)/2) → ZMod p) i *
        shiftCoeffs ((p-1)/2) c (Pi.single f.2 1) e.2) =
        shiftCoeffs ((p-1)/2) c (Pi.single f.2 1) e.2 •
          (Pi.single f.1 (1 : ZMod p) : Fin ((p-1)/2) → ZMod p) := by
    funext i
    simp [mul_comm]
  rw [houter, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem pairingMatrix_translation_invariant (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ZMod p) :
    (pairTranslationMatrix p c).transpose * pairingMatrix p *
      pairTranslationMatrix p c = pairingMatrix p := by
  unfold pairTranslationMatrix pairingMatrix
  rw [← LinearMap.BilinForm.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro P
  apply LinearMap.ext
  intro Q
  exact pairing_translate_all p hp c P Q

end AsymptoticSierksma
