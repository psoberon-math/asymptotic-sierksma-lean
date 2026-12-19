module

public import AsymptoticSierksma.Nondegenerate

/-! The actual pairing in the ordinary monomial basis. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

/-- A coordinate basis vector evaluates to the corresponding monomial. -/
theorem evalBox_single (p : ℕ)
    (e : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) (x y : ZMod p) :
    evalBox p (Pi.single e 1) x y = x ^ e.1.val * y ^ e.2.val := by
  obtain ⟨i,j⟩ := e
  simp [evalBox, Pi.single_apply, Prod.mk.injEq, ite_and, ite_mul]

/-- Matrix entries are the paper's weighted sums of ordinary monomials. -/
theorem pairing_single_single (p : ℕ)
    (e f : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) :
    pairing p (Pi.single e 1) (Pi.single f 1) =
      ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) *
            ((x.val : ZMod p) ^ e.1.val * (y.val : ZMod p) ^ e.2.val) *
            ((x.val : ZMod p) ^ f.1.val * (y.val : ZMod p) ^ f.2.val)
        else 0 := by
  simp only [pairing, evalBox_single]

/-- The bundled Gram matrix agrees entry by entry with the explicit weighted
residue formula, so no algebraic hypothesis is hidden in the matrix definition. -/
theorem pairingMatrix_apply (p : ℕ)
    (e f : Fin ((p - 1) / 2) × Fin ((p - 1) / 2)) :
    pairingMatrix p e f =
      ∑ x : Fin p, ∑ y : Fin p,
        if x.val < y.val then
          ((x.val : ZMod p) - y.val + 1) *
            ((x.val : ZMod p) ^ e.1.val * (y.val : ZMod p) ^ e.2.val) *
            ((x.val : ZMod p) ^ f.1.val * (y.val : ZMod p) ^ f.2.val)
        else 0 := by
  rw [pairingMatrix, LinearMap.BilinForm.toMatrix'_apply]
  exact pairing_single_single p e f

end AsymptoticSierksma
