module
public import AsymptoticSierksma.Carry
public import AsymptoticSierksma.OrderedJoin

/-!
# Integral vertex corrections for the carry cocycle

Changing an equivariant choice of vertex labels changes the carry cochain
by an explicitly constructed coboundary. The correction is the integer
least-lift difference divided by p, with divisibility proved below.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The integral edge-lift difference after correcting the vertex lifts. -/
def carryCorrectionNumerator (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ℤ :=
  ((b₀-b₁).val : ℤ) - ((a₀-a₁).val : ℤ) +
    ((a₀-b₀).val : ℤ) - ((a₁-b₁).val : ℤ)

/-- Divide the corrected lift difference by the modulus. -/
def carryCorrectionInt (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ℤ :=
  carryCorrectionNumerator p a₀ a₁ b₀ b₁ / (p : ℤ)

/-- The correction is the difference of two actual integral carries. -/
theorem carryCorrectionInt_eq (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    carryCorrectionInt p a₀ a₁ b₀ b₁ =
      carryInt p a₀ b₀ b₁ - carryInt p a₀ a₁ b₁ := by
  have hn : carryCorrectionNumerator p a₀ a₁ b₀ b₁ =
      (p : ℤ) * (carryInt p a₀ b₀ b₁ - carryInt p a₀ a₁ b₁) := by
    rw [mul_sub, modulus_mul_carryInt, modulus_mul_carryInt]
    unfold carryCorrectionNumerator carryNumerator
    ring
  rw [carryCorrectionInt, hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]

/-- Exact divisibility: the numerator is p times the specified integer cochain. -/
theorem modulus_mul_carryCorrectionInt (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    (p : ℤ) * carryCorrectionInt p a₀ a₁ b₀ b₁ = carryCorrectionNumerator p a₀ a₁ b₀ b₁ := by
  rw [carryCorrectionInt_eq, mul_sub, modulus_mul_carryInt, modulus_mul_carryInt]
  unfold carryNumerator carryCorrectionNumerator
  ring

/-- The actual integer boundary of the correction is the carry difference. -/
theorem carryCorrectionInt_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    carryCorrectionInt p a₁ a₂ b₁ b₂ - carryCorrectionInt p a₀ a₂ b₀ b₂ +
      carryCorrectionInt p a₀ a₁ b₀ b₁ =
        carryInt p b₀ b₁ b₂ - carryInt p a₀ a₁ a₂ := by
  have hh : (p : ℤ) *
      (carryCorrectionInt p a₁ a₂ b₁ b₂ - carryCorrectionInt p a₀ a₂ b₀ b₂ +
        carryCorrectionInt p a₀ a₁ b₀ b₁ -
        (carryInt p b₀ b₁ b₂ - carryInt p a₀ a₁ a₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_carryCorrectionInt, modulus_mul_carryInt,
      carryCorrectionNumerator, carryNumerator]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

/-- The explicit finite-field primitive for a change of labels. -/
def carryCorrection (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ZMod p :=
  carryCorrectionInt p a₀ a₁ b₀ b₁

theorem carryCorrection_eq (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    carryCorrection p a₀ a₁ b₀ b₁ = carry p a₀ b₀ b₁ - carry p a₀ a₁ b₁ := by
  simp only [carryCorrection, carryCorrectionInt_eq, Int.cast_sub, carry]

theorem carryCorrection_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    carryCorrection p a₁ a₂ b₁ b₂ - carryCorrection p a₀ a₂ b₀ b₂ +
      carryCorrection p a₀ a₁ b₀ b₁ = carry p b₀ b₁ b₂ - carry p a₀ a₁ a₂ := by
  have h := congrArg (fun n : ℤ => (n : ZMod p))
    (carryCorrectionInt_coboundary p a₀ a₁ a₂ b₀ b₁ b₂)
  simpa only [Int.cast_sub, Int.cast_add, carryCorrection, carry] using h

@[simp]
theorem carryCorrection_translate (p : ℕ) (a₀ a₁ b₀ b₁ t : ZMod p) :
    carryCorrection p (a₀+t) (a₁+t) (b₀+t) (b₁+t) = carryCorrection p a₀ a₁ b₀ b₁ := by
  simp only [carryCorrection, carryCorrectionInt, carryCorrectionNumerator, add_sub_add_right_eq_sub]

/-- Label correction by a constant on each vertex orbit, evaluated on actual faces. -/
def carryShiftCochain (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) N 2 :=
  ⟨fun σ => carry p (σ.colors 0+h (σ.positions 0))
    (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2)), by
      intro σ t
      change carry p ((σ.colors 0+t)+h (σ.positions 0))
        ((σ.colors 1+t)+h (σ.positions 1)) ((σ.colors 2+t)+h (σ.positions 2)) = _
      simp only [add_right_comm _ t, carry_translate]⟩

/-- The primitive is invariant because the old and new labels translate together. -/
def carryShiftPrimitive (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) N 1 :=
  ⟨fun σ => carryCorrection p (σ.colors 0) (σ.colors 1)
      (σ.colors 0+h (σ.positions 0)) (σ.colors 1+h (σ.positions 1)), by
      intro σ t
      change carryCorrection p (σ.colors 0+t) (σ.colors 1+t)
        ((σ.colors 0+t)+h (σ.positions 0)) ((σ.colors 1+t)+h (σ.positions 1)) = _
      simp only [add_right_comm _ t, carryCorrection_translate]⟩

/-- Vertex correction is an actual coboundary in the ordered orbit cochain complex. -/
theorem carryShift_sub_eq_coboundary (p N : ℕ) [Fact p.Prime]
    (h : Fin (N+1) → ZMod p) :
    carryShiftCochain p N h - carryShiftCochain p N 0 =
      joinCoboundary (ZMod p) (ZMod p) N 1 (carryShiftPrimitive p N h) := by
  apply Subtype.ext
  funext σ
  change carry p (σ.colors 0+h (σ.positions 0))
      (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2)) -
      carry p (σ.colors 0+0) (σ.colors 1+0) (σ.colors 2+0) = _
  simp only [add_zero]
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, carryShiftPrimitive, OrderedJoinFace.delete]
  have hh := carryCorrection_coboundary p (σ.colors 0) (σ.colors 1) (σ.colors 2)
    (σ.colors 0+h (σ.positions 0)) (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2))
  linear_combination -hh

section EquivariantLabels
variable (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ : H →+ ZMod p)

/-- A choice of character labels on vertices, equivariant through χ. -/
def EquivariantVertexLabel :=
  {a : Fin (N+1) → H → ZMod p // ∀ i x t, a i (x+t) = a i x + χ t}

/-- The actual least-lift carry cochain associated to equivariant vertex labels. -/
def vertexCarryCochain (a : EquivariantVertexLabel p N H χ) :
    OrderedJoinCochain (ZMod p) H N 2 :=
  ⟨fun σ => carry p (a.val (σ.positions 0) (σ.colors 0))
    (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)), by
      intro σ t
      change carry p (a.val (σ.positions 0) (σ.colors 0+t))
        (a.val (σ.positions 1) (σ.colors 1+t)) (a.val (σ.positions 2) (σ.colors 2+t)) = _
      simp only [a.property, carry_translate]⟩

/-- The integral label-change correction, reduced modulo p, on actual edges. -/
def vertexCarryPrimitive (a b : EquivariantVertexLabel p N H χ) :
    OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => carryCorrection p
      (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change carryCorrection p
        (a.val (σ.positions 0) (σ.colors 0+t)) (a.val (σ.positions 1) (σ.colors 1+t))
        (b.val (σ.positions 0) (σ.colors 0+t)) (b.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property, b.property, carryCorrection_translate]⟩

/-- Two equivariant choices of labels through the same character yield
carry cochains differing by this explicit genuine coboundary. -/
theorem vertexCarry_sub_eq_coboundary (a b : EquivariantVertexLabel p N H χ) :
    vertexCarryCochain p N H χ b - vertexCarryCochain p N H χ a =
      joinCoboundary (ZMod p) H N 1 (vertexCarryPrimitive p N H χ a b) := by
  apply Subtype.ext
  funext σ
  change carry p (b.val (σ.positions 0) (σ.colors 0))
      (b.val (σ.positions 1) (σ.colors 1)) (b.val (σ.positions 2) (σ.colors 2)) -
    carry p (a.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, vertexCarryPrimitive, OrderedJoinFace.delete]
  have hh := carryCorrection_coboundary p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
    (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
    (b.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

end EquivariantLabels
end AsymptoticSierksma
