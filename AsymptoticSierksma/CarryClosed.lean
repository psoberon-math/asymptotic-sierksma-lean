module
public import AsymptoticSierksma.CarryLinearity
public import AsymptoticSierksma.GradedCochains

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual vertex-label carry cochain is closed in the signed orbit complex. -/
theorem vertexCarry_closed (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ : H →+ ZMod p) (a : EquivariantVertexLabel p N H χ) :
    joinCoboundary (ZMod p) H N 2 (vertexCarryCochain p N H χ a) = 0 := by
  apply Subtype.ext
  funext σ
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, vertexCarryCochain, OrderedJoinFace.delete]
  norm_num [Fin.succAbove] at ⊢
  have hh := carry_cocycle p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2)) (a.val (σ.positions 3) (σ.colors 3))
  linear_combination hh

/-- The explicit primitive for changing both label choices in two carry factors. -/
def vertexCarryCupPrimitive (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ ψ : H →+ ZMod p)
    (a a' : EquivariantVertexLabel p N H χ) (b b' : EquivariantVertexLabel p N H ψ) :
    OrderedJoinCochain (ZMod p) H N 3 :=
  orderedCupPrimitive (ZMod p) H
    (vertexCarryPrimitive p N H χ a a') (vertexCarryCochain p N H χ a)
    (vertexCarryPrimitive p N H ψ b b') (vertexCarryCochain p N H ψ b')

/-- Actual two-factor carry naturality, with its primitive constructed from
the least-lift corrections and the signed Alexander--Whitney formula. -/
theorem vertexCarryCup_sub_eq_coboundary (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ ψ : H →+ ZMod p)
    (a a' : EquivariantVertexLabel p N H χ) (b b' : EquivariantVertexLabel p N H ψ) :
    orderedCup (ZMod p) H (vertexCarryCochain p N H χ a') (vertexCarryCochain p N H ψ b') -
      orderedCup (ZMod p) H (vertexCarryCochain p N H χ a) (vertexCarryCochain p N H ψ b) =
    joinCoboundary (ZMod p) H N 3 (vertexCarryCupPrimitive p N H χ ψ a a' b b') := by
  symm
  exact orderedCupPrimitive_coboundary_eq (ZMod p) H
    (vertexCarryPrimitive p N H χ a a')
    (vertexCarryCochain p N H χ a') (vertexCarryCochain p N H χ a)
    (vertexCarryPrimitive p N H ψ b b')
    (vertexCarryCochain p N H ψ b') (vertexCarryCochain p N H ψ b)
    (vertexCarry_sub_eq_coboundary p N H χ a a').symm
    (vertexCarry_sub_eq_coboundary p N H ψ b b').symm
    (vertexCarry_closed p N H χ a) (vertexCarry_closed p N H ψ b')

end AsymptoticSierksma
