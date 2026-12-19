module
public import AsymptoticSierksma.ShiftedCarryCup
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Consecutive tuple restriction, including shared endpoints. -/
def tupleSegment {K : Type*} {q : ℕ} (c : Fin (q+1) → K) (s r : ℕ) (h : s+r≤q) :
    Fin (r+1) → K := fun i => c ⟨s+i.val,by omega⟩

/-- The scalar primitive on arbitrary vertex-label tuples. This is the
ordered AW telescoping formula with its actual least-lift edge correction. -/
def carryPowerCorrection (p : ℕ) : (k : ℕ) →
    (Fin (2*k+2) → ZMod p) → (Fin (2*k+2) → ZMod p) → ZMod p
  | 0,a,b => carryCorrection p (a 0) (a 1) (b 0) (b 1)
  | k+1,a,b =>
      carryCorrection p (a 0) (a 1) (b 0) (b 1) *
        carryCupCoefficient p (k+1) (tupleSegment b 1 (2*(k+1)) (by omega)) +
      carry p (a 0) (a 1) (a 2) * carryPowerCorrection p k
        (tupleSegment a 2 (2*k+1) (by omega)) (tupleSegment b 2 (2*k+1) (by omega))

/-- Evaluation of the checked cochain primitive depends only on its vertex
label tuple, hence works for arbitrary lists with repeated vertices. -/
theorem evenCupPowerPrimitive_vertexCarry_apply (p N : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] (χ : H →+ ZMod p)
    (a b : EquivariantVertexLabel p N H χ) (k : ℕ)
    (σ : OrderedJoinFace N (2*k+1) H) :
    evenCupPowerPrimitive (ZMod p) H N
      (vertexCarryCochain p N H χ b) (vertexCarryCochain p N H χ a)
      (vertexCarryPrimitive p N H χ a b) k σ =
    carryPowerCorrection p k (fun i => a.val (σ.positions i) (σ.colors i))
      (fun i => b.val (σ.positions i) (σ.colors i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evenCupPowerPrimitive,cochainDegreeEquiv_apply]
    simp only [orderedCupPrimitive,map_add,map_smul]
    change orderedCup (ZMod p) H _ _ _ + (-1 : ZMod p)^2 *
      cochainDegreeEquiv (ZMod p) H N _ (orderedCup (ZMod p) H _ _) _ = _
    rw [orderedCup_apply,cochainDegreeEquiv_apply,orderedCup_apply,ih,
      evenCupPower_vertexCarry_apply]
    simp only [OrderedJoinFace.segment_castDegree,even_two.neg_one_pow,one_mul]
    rfl

/-- The carry cup coefficient is a cocycle on every tuple, with no
injectivity, distinctness, simplicial-face or nondegeneracy assumption. -/
theorem carryCupCoefficient_cocycle (p k : ℕ) [Fact p.Prime]
    (c : Fin (2*k+2) → ZMod p) :
    (∑ i : Fin (2*k+2), (-1 : ZMod p)^i.val *
      carryCupCoefficient p k (fun j => c (i.succAbove j))) = 0 := by
  let a := shiftVertexLabel p (2*k+1) c
  let u := vertexCarryCochain p (2*k+1) (ZMod p) (AddMonoidHom.id (ZMod p)) a
  let σ : OrderedJoinFace (2*k+1) (2*k+1) (ZMod p) := OrderedJoinFace.top (fun _ => 0)
  have hh := congrArg (fun z : OrderedJoinCochain (ZMod p) (ZMod p) (2*k+1) (2*k+1) => z σ)
    (evenCupPower_closed (ZMod p) (ZMod p) (2*k+1) u
      (vertexCarry_closed p _ _ _ a) k)
  rw [joinCoboundary_apply] at hh
  simp_rw [u,evenCupPower_vertexCarry_apply] at hh
  simpa only [a,σ,shiftVertexLabel,OrderedJoinFace.delete,OrderedJoinFace.top,
    RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,OrderIso.refl_apply,
    Fin.succAboveOrderEmb_apply,zero_add,Submodule.coe_zero,Pi.zero_apply] using hh

/-- The explicit tuple primitive has the actual signed carry-power difference
as its boundary, even on degenerate lists. -/
theorem carryPowerCorrection_coboundary (p k : ℕ) [Fact p.Prime]
    (a b : Fin (2*k+3) → ZMod p) :
    (∑ i : Fin (2*k+3), (-1 : ZMod p)^i.val * carryPowerCorrection p k
      (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j))) =
    carryCupCoefficient p (k+1) b - carryCupCoefficient p (k+1) a := by
  let A := shiftVertexLabel p (2*k+2) a
  let B := shiftVertexLabel p (2*k+2) b
  let σ : OrderedJoinFace (2*k+2) (2*k+2) (ZMod p) := OrderedJoinFace.top (fun _ => 0)
  have hh := congrArg (fun z : OrderedJoinCochain (ZMod p) (ZMod p) (2*k+2) (2*k+2) => z σ)
    (evenCupPowerPrimitive_coboundary (ZMod p) (ZMod p) (2*k+2)
      (vertexCarryCochain p _ _ _ B) (vertexCarryCochain p _ _ _ A)
      (vertexCarryPrimitive p _ _ _ A B)
      (vertexCarry_sub_eq_coboundary p _ _ _ A B).symm
      (vertexCarry_closed p _ _ _ B) (vertexCarry_closed p _ _ _ A) k)
  rw [joinCoboundary_apply] at hh
  simp_rw [evenCupPowerPrimitive_vertexCarry_apply] at hh
  simp only [cochainDegreeEquiv_apply,Submodule.coe_sub,Pi.sub_apply] at hh
  simp_rw [evenCupPower_vertexCarry_apply] at hh
  convert hh using 1 <;> simp [A,B,σ,shiftVertexLabel,OrderedJoinFace.delete,OrderedJoinFace.top,OrderedJoinFace.castDegree,OrderIso.refl,Equiv.refl]

end AsymptoticSierksma
