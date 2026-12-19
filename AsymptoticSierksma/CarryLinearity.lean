module
public import AsymptoticSierksma.CarryNaturality

/-! Explicit integral edge corrections prove additivity and scalar linearity
of character carry classes in the actual ordered cochain complex. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The error between the least lift of a sum and the sum of the least lifts. -/
def liftAddCorrectionNumerator (p : ℕ) (a b : ZMod p) : ℤ :=
  ((a+b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ)

def liftAddCorrectionInt (p : ℕ) (a b : ZMod p) : ℤ :=
  liftAddCorrectionNumerator p a b / (p : ℤ)

theorem modulus_mul_liftAddCorrectionInt (p : ℕ) [NeZero p] (a b : ZMod p) :
    (p : ℤ) * liftAddCorrectionInt p a b = liftAddCorrectionNumerator p a b := by
  have hd : (p : ℤ) ∣ liftAddCorrectionNumerator p a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [liftAddCorrectionNumerator, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd)

def liftScaleCorrectionNumerator (p : ℕ) (c a : ZMod p) : ℤ :=
  ((c*a).val : ℤ) - (c.val : ℤ) * (a.val : ℤ)

def liftScaleCorrectionInt (p : ℕ) (c a : ZMod p) : ℤ :=
  liftScaleCorrectionNumerator p c a / (p : ℤ)

theorem modulus_mul_liftScaleCorrectionInt (p : ℕ) [NeZero p] (c a : ZMod p) :
    (p : ℤ) * liftScaleCorrectionInt p c a = liftScaleCorrectionNumerator p c a := by
  have hd : (p : ℤ) ∣ liftScaleCorrectionNumerator p c a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [liftScaleCorrectionNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd)

/-- Integral additivity error is the boundary of the explicit edge correction. -/
theorem carryInt_add_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    liftAddCorrectionInt p (a₁-a₂) (b₁-b₂) -
      liftAddCorrectionInt p (a₀-a₂) (b₀-b₂) +
      liftAddCorrectionInt p (a₀-a₁) (b₀-b₁) =
    carryInt p (a₀+b₀) (a₁+b₁) (a₂+b₂) -
      carryInt p a₀ a₁ a₂ - carryInt p b₀ b₁ b₂ := by
  have hh : (p : ℤ) *
      (liftAddCorrectionInt p (a₁-a₂) (b₁-b₂) -
        liftAddCorrectionInt p (a₀-a₂) (b₀-b₂) +
        liftAddCorrectionInt p (a₀-a₁) (b₀-b₁) -
        (carryInt p (a₀+b₀) (a₁+b₁) (a₂+b₂) -
          carryInt p a₀ a₁ a₂ - carryInt p b₀ b₁ b₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_liftAddCorrectionInt, modulus_mul_carryInt,
      liftAddCorrectionNumerator, carryNumerator, add_sub_add_comm]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

/-- Integral scalar error is the boundary of the explicit edge correction. -/
theorem carryInt_scale_coboundary (p : ℕ) [NeZero p]
    (c a₀ a₁ a₂ : ZMod p) :
    liftScaleCorrectionInt p c (a₁-a₂) - liftScaleCorrectionInt p c (a₀-a₂) +
      liftScaleCorrectionInt p c (a₀-a₁) =
    carryInt p (c*a₀) (c*a₁) (c*a₂) - (c.val : ℤ) * carryInt p a₀ a₁ a₂ := by
  have hh : (p : ℤ) *
      (liftScaleCorrectionInt p c (a₁-a₂) - liftScaleCorrectionInt p c (a₀-a₂) +
        liftScaleCorrectionInt p c (a₀-a₁) -
        (carryInt p (c*a₀) (c*a₁) (c*a₂) - (c.val : ℤ) * carryInt p a₀ a₁ a₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_liftScaleCorrectionInt, mul_left_comm (p:ℤ) (c.val:ℤ),
      modulus_mul_carryInt, liftScaleCorrectionNumerator, carryNumerator]
    simp only [← mul_sub]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

def liftAddCorrection (p : ℕ) (a b : ZMod p) : ZMod p := liftAddCorrectionInt p a b

def liftScaleCorrection (p : ℕ) (c a : ZMod p) : ZMod p := liftScaleCorrectionInt p c a

theorem carry_add_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    liftAddCorrection p (a₁-a₂) (b₁-b₂) - liftAddCorrection p (a₀-a₂) (b₀-b₂) +
      liftAddCorrection p (a₀-a₁) (b₀-b₁) =
    carry p (a₀+b₀) (a₁+b₁) (a₂+b₂) - carry p a₀ a₁ a₂ - carry p b₀ b₁ b₂ := by
  have hh := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_add_coboundary p a₀ a₁ a₂ b₀ b₁ b₂)
  simpa only [Int.cast_sub, Int.cast_add, liftAddCorrection, carry] using hh

theorem carry_scale_coboundary (p : ℕ) [NeZero p] (c a₀ a₁ a₂ : ZMod p) :
    liftScaleCorrection p c (a₁-a₂) - liftScaleCorrection p c (a₀-a₂) +
      liftScaleCorrection p c (a₀-a₁) =
    carry p (c*a₀) (c*a₁) (c*a₂) - c * carry p a₀ a₁ a₂ := by
  have hh := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_scale_coboundary p c a₀ a₁ a₂)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    liftScaleCorrection, carry] using hh

section LabelLinearity
variable (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]

/-- Sum of two actual equivariant label choices. -/
def addVertexLabel (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    EquivariantVertexLabel p N H (χ+ψ) :=
  ⟨fun i x => a.val i x+b.val i x, by
    intro i x t
    simp only [a.property,b.property,AddMonoidHom.add_apply]
    ring⟩

/-- Scalar multiplication of an actual equivariant label choice. -/
def scaleVertexLabel (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) : EquivariantVertexLabel p N H (c • χ) :=
  ⟨fun i x => c*a.val i x, by
    intro i x t
    simp only [a.property, mul_add, AddMonoidHom.smul_apply, smul_eq_mul]⟩

/-- The primitive of character additivity is defined by integer least lifts. -/
def vertexCarryAddPrimitive (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => liftAddCorrection p
      (a.val (σ.positions 0) (σ.colors 0)-a.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 0) (σ.colors 0)-b.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change liftAddCorrection p
        (a.val (σ.positions 0) (σ.colors 0+t)-a.val (σ.positions 1) (σ.colors 1+t))
        (b.val (σ.positions 0) (σ.colors 0+t)-b.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property,b.property,add_sub_add_right_eq_sub]⟩

/-- Additivity of character carry cocycles, as an explicit actual coboundary. -/
theorem vertexCarry_add_sub_eq_coboundary (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    vertexCarryCochain p N H (χ+ψ) (addVertexLabel p N H χ ψ a b) -
      (vertexCarryCochain p N H χ a + vertexCarryCochain p N H ψ b) =
    joinCoboundary (ZMod p) H N 1 (vertexCarryAddPrimitive p N H χ ψ a b) := by
  apply Subtype.ext
  funext σ
  change carry p
      (a.val (σ.positions 0) (σ.colors 0)+b.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)+b.val (σ.positions 1) (σ.colors 1))
      (a.val (σ.positions 2) (σ.colors 2)+b.val (σ.positions 2) (σ.colors 2)) -
    (carry p (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
      (a.val (σ.positions 2) (σ.colors 2)) +
    carry p (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 2) (σ.colors 2))) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ,vertexCarryAddPrimitive,OrderedJoinFace.delete]
  have hh := carry_add_coboundary p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
    (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
    (b.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

/-- The primitive of scalar linearity is defined by integer least lifts. -/
def vertexCarryScalePrimitive (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) : OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => liftScaleCorrection p c
      (a.val (σ.positions 0) (σ.colors 0)-a.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change liftScaleCorrection p c
        (a.val (σ.positions 0) (σ.colors 0+t)-a.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property,add_sub_add_right_eq_sub]⟩

/-- Scalar linearity of character carry cocycles, with the actual field scalar. -/
theorem vertexCarry_scale_sub_eq_coboundary (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) :
    vertexCarryCochain p N H (c • χ) (scaleVertexLabel p N H χ c a) -
      c • vertexCarryCochain p N H χ a =
    joinCoboundary (ZMod p) H N 1 (vertexCarryScalePrimitive p N H χ c a) := by
  apply Subtype.ext
  funext σ
  change carry p (c*a.val (σ.positions 0) (σ.colors 0))
      (c*a.val (σ.positions 1) (σ.colors 1)) (c*a.val (σ.positions 2) (σ.colors 2)) -
    c * carry p (a.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ,vertexCarryScalePrimitive,OrderedJoinFace.delete]
  have hh := carry_scale_coboundary p c
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

end LabelLinearity
end AsymptoticSierksma
