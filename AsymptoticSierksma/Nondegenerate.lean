module
public import AsymptoticSierksma.Radical
public import AsymptoticSierksma.CutInvariance
public import AsymptoticSierksma.FixedTest
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual ordered-residue pairing is invariant under simultaneous translation. -/
theorem pairing_translate (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (P Q : PolyBox p) :
    pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q := by
  unfold pairing
  simp_rw [eval_translateBox]
  exact pairing_cut_invariance p P Q

/-- Appendix A's fixed-degree pairing is nondegenerate for every odd prime.
The polynomials have degree less than (p−1)/2 in each variable and the
sum is exactly over ordinary residues 0 ≤ x < y < p, with weight x−y+1. -/
theorem fixed_degree_pairing_nondegenerate (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∀ P : PolyBox p, (∀ Q : PolyBox p, pairing p P Q = 0) → P = 0 := by
  apply pairing_nondegenerate_of_fixed_test p (pairing_translate p hp)
  intro P hP0 hP
  exact fixed_pairing_test p hp P hP0 (evalBox_fixed_difference p P hP)

/-- The same actual pairing, bundled as a bilinear form. -/
def pairingForm (p : ℕ) : LinearMap.BilinForm (ZMod p) (PolyBox p) where
  toFun P :=
    { toFun := pairing p P
      map_add' Q R := by
        rw [pairing_comm, pairing_add_left, pairing_comm p Q P, pairing_comm p R P]
      map_smul' c Q := by rw [pairing_comm, pairing_smul_left, pairing_comm p Q P]; rfl }
  map_add' P R := by
    apply LinearMap.ext
    intro Q
    exact pairing_add_left p P R Q
  map_smul' c P := by
    apply LinearMap.ext
    intro Q
    exact pairing_smul_left p c P Q

theorem pairingForm_nondegenerate (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (pairingForm p).Nondegenerate :=
  ⟨fixed_degree_pairing_nondegenerate p hp, fun P hP =>
    fixed_degree_pairing_nondegenerate p hp P (fun Q => by
      rw [pairing_comm]; exact hP Q)⟩

/-- The reference pairing gives an honest linear equivalence to the dual. -/
def pairingToDual (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    PolyBox p ≃ₗ[ZMod p] Module.Dual (ZMod p) (PolyBox p) :=
  (pairingForm p).toDual (pairingForm_nondegenerate p hp)

/-- The ordinary Gram matrix of the actual pairing. -/
def pairingMatrix (p : ℕ) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  (pairingForm p).toMatrix'

theorem pairingMatrix_isUnit (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsUnit (pairingMatrix p) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr
    ((pairingForm_nondegenerate p hp).toMatrix').det_ne_zero

end AsymptoticSierksma
