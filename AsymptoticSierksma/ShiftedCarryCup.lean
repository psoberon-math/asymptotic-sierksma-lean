module
public import AsymptoticSierksma.EvenCupPower
public import AsymptoticSierksma.PositionShift
public import AsymptoticSierksma.RootedSupport
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Iterated genuine AW cup products evaluate as the independently stated
consecutive-triangle carry product on the actual vertex labels. -/
theorem evenCupPower_vertexCarry_apply (p N : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] (χ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (k : ℕ) (σ : OrderedJoinFace N (2*k) H) :
    evenCupPower (ZMod p) H N (vertexCarryCochain p N H χ a) k σ =
      carryCupCoefficient p k (fun i => a.val (σ.positions i) (σ.colors i)) := by
  induction k with
  | zero => simp [evenCupPower,carryCupCoefficient]
  | succ k ih =>
    rw [evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,ih,carryCupCoefficient_succ]
    simp only [OrderedJoinFace.segment_castDegree]
    change carry p _ _ _ * carryCupCoefficient p k _ = carry p _ _ _ * carryCupCoefficient p k _
    congr 1
    congr 1
    funext i
    simp [OrderedJoinFace.segment,colorsDropTwo,Nat.add_comm]

/-- A standard character label with its position-dependent correction. -/
def shiftVertexLabel (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    EquivariantVertexLabel p N (ZMod p) (AddMonoidHom.id (ZMod p)) :=
  ⟨fun i x => x+h i, by intro i x t; simp [add_right_comm]⟩

@[simp]
theorem vertexCarry_shiftVertexLabel (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    vertexCarryCochain p N (ZMod p) (AddMonoidHom.id (ZMod p)) (shiftVertexLabel p N h) =
      carryShiftCochain p N h := rfl

/-- The actual per-position pullback of the explicit reference is its
AW power with the shifted degree-two carry cochain. -/
theorem positionShift_carryCup_eq_power (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*k+1) → ZMod p) :
    positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) h (carryCupCochain p k) =
      evenCupPower (ZMod p) (ZMod p) (2*k) (carryShiftCochain p (2*k) h) k := by
  apply Subtype.ext
  funext σ
  rw [← vertexCarry_shiftVertexLabel, evenCupPower_vertexCarry_apply]
  rfl

/-- The unshifted explicit reference is the same actual AW power. -/
theorem carryCup_eq_power (p k : ℕ) [Fact p.Prime] :
    carryCupCochain p k =
      evenCupPower (ZMod p) (ZMod p) (2*k) (carryShiftCochain p (2*k) 0) k := by
  have hh := positionShift_carryCup_eq_power p k 0
  have hz : positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) 0 (carryCupCochain p k) =
      carryCupCochain p k := by
    apply Subtype.ext
    funext σ
    rw [positionShiftCochain_apply]
    apply congrArg (fun σ => carryCupCochain p k σ)
    ext i <;> simp [OrderedJoinFace.positionShift]
  exact hz.symm.trans hh

/-- An explicit primitive for the shifted reference in positive even degree. -/
def shiftedCarryCupPrimitive (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*(k+1)+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) :=
  evenCupPowerPrimitive (ZMod p) (ZMod p) (2*(k+1))
    (carryShiftCochain p (2*(k+1)) h) (carryShiftCochain p (2*(k+1)) 0)
    (carryShiftPrimitive p (2*(k+1)) h) k

/-- Every independent position shift of the actual reference differs by a
genuine signed coboundary, with an explicit common formula for its primitive. -/
theorem positionShift_carryCup_sub_eq_coboundary (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*(k+1)+1) → ZMod p) :
    positionShiftCochain (ZMod p) (ZMod p) (2*(k+1)) (2*(k+1)) h (carryCupCochain p (k+1)) -
      carryCupCochain p (k+1) =
    joinCoboundary (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) (shiftedCarryCupPrimitive p k h) := by
  rw [positionShift_carryCup_eq_power,carryCup_eq_power]
  symm
  exact evenCupPowerPrimitive_coboundary (ZMod p) (ZMod p) (2*(k+1))
    (carryShiftCochain p (2*(k+1)) h) (carryShiftCochain p (2*(k+1)) 0)
    (carryShiftPrimitive p (2*(k+1)) h) (carryShift_sub_eq_coboundary p _ h).symm
    (by rw [← vertexCarry_shiftVertexLabel]; exact vertexCarry_closed p _ _ _ _)
    (by rw [← vertexCarry_shiftVertexLabel]; exact vertexCarry_closed p _ _ _ _) k

end AsymptoticSierksma
