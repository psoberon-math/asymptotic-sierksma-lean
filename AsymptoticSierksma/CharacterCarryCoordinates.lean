module

public import AsymptoticSierksma.StaircaseReference
public import AsymptoticSierksma.CarryLinearity

/-! The explicit finite character-to-coordinate carry transgression. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I]

/-- The additive character of the color vector represented by its coefficient vector. -/
def carryCharacter (p : ℕ) (c : I → ZMod p) : (I → ZMod p) →+ ZMod p where
  toFun x := ∑i,c i*x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

/-- The exact integer error between the character's least lift and the
sum of scaled least coordinate lifts. -/
def characterLiftNumerator (p : ℕ) (c x : I → ZMod p) : ℤ :=
  ((carryCharacter p c x).val : ℤ) - ∑i,((c i).val : ℤ) * (x i).val

def characterLiftCorrectionInt (p : ℕ) (c x : I → ZMod p) : ℤ :=
  characterLiftNumerator p c x / p

theorem modulus_mul_characterLiftCorrectionInt (p : ℕ) [NeZero p] (c x : I → ZMod p) :
    (p : ℤ) * characterLiftCorrectionInt p c x = characterLiftNumerator p c x := by
  have hd : (p : ℤ) ∣ characterLiftNumerator p c x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [characterLiftNumerator,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,carryCharacter,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_self]
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd)

/-- The finite linearity error of the integral carry is an exact edge boundary. -/
theorem characterCarryInt_coboundary (p : ℕ) [NeZero p] (c x₀ x₁ x₂ : I → ZMod p) :
    characterLiftCorrectionInt p c (x₁-x₂) - characterLiftCorrectionInt p c (x₀-x₂) +
      characterLiftCorrectionInt p c (x₀-x₁) =
    carryInt p (carryCharacter p c x₀) (carryCharacter p c x₁) (carryCharacter p c x₂) -
      ∑i,(c i).val * carryInt p (x₀ i) (x₁ i) (x₂ i) := by
  have hh : (p : ℤ) *
      (characterLiftCorrectionInt p c (x₁-x₂) - characterLiftCorrectionInt p c (x₀-x₂) +
        characterLiftCorrectionInt p c (x₀-x₁) -
        (carryInt p (carryCharacter p c x₀) (carryCharacter p c x₁) (carryCharacter p c x₂) -
          ∑i,(c i).val * carryInt p (x₀ i) (x₁ i) (x₂ i))) = 0 := by
    simp only [mul_sub,mul_add,modulus_mul_characterLiftCorrectionInt,
      modulus_mul_carryInt,Finset.mul_sum]
    simp_rw [mul_left_comm (p : ℤ),modulus_mul_carryInt]
    simp only [characterLiftNumerator,map_sub,carryNumerator,Pi.sub_apply]
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

def characterLiftCorrection (p : ℕ) (c x : I → ZMod p) : ZMod p :=
  characterLiftCorrectionInt p c x

theorem characterCarry_coboundary (p : ℕ) [NeZero p] (c x₀ x₁ x₂ : I → ZMod p) :
    characterLiftCorrection p c (x₁-x₂) - characterLiftCorrection p c (x₀-x₂) +
      characterLiftCorrection p c (x₀-x₁) =
    carry p (carryCharacter p c x₀) (carryCharacter p c x₁) (carryCharacter p c x₂) -
      ∑i,c i * carry p (x₀ i) (x₁ i) (x₂ i) := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (characterCarryInt_coboundary p c x₀ x₁ x₂)
  simpa only [characterLiftCorrection,carry,Int.cast_sub,Int.cast_add,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using h

/-- Original-position labels of an actual character of the color group. -/
def characterVertexLabel (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    EquivariantVertexLabel p N (I → ZMod p) (carryCharacter p c) :=
  ⟨fun _ x => carryCharacter p c x, fun _ x t => map_add _ x t⟩

/-- The actual ordered carry cocycle associated to a character vector. -/
def characterCarryCochain (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N 2 :=
  vertexCarryCochain p N (I → ZMod p) (carryCharacter p c) (characterVertexLabel p N c)

@[simp]
theorem characterCarryCochain_apply (p N : ℕ) [Fact p.Prime] (c : I → ZMod p)
    (σ : OrderedJoinFace N 2 (I → ZMod p)) :
    characterCarryCochain p N c σ = carry p
      (carryCharacter p c (σ.colors 0)) (carryCharacter p c (σ.colors 1))
      (carryCharacter p c (σ.colors 2)) := rfl

/-- A completely explicit invariant edge primitive for finite character linearity. -/
def characterCoordinatePrimitive (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N 1 :=
  ⟨fun σ => characterLiftCorrection p c (σ.colors 0-σ.colors 1), by
    intro σ t
    change characterLiftCorrection p c ((σ.colors 0+t)-(σ.colors 1+t)) = _
    rw [add_sub_add_right_eq_sub]⟩

/-- Character carry and the corresponding linear combination of coordinate
carries differ by this genuine signed edge coboundary. -/
theorem characterCoordinatePrimitive_coboundary (p N : ℕ) [Fact p.Prime]
    (c : I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N 1 (characterCoordinatePrimitive p N c) =
      characterCarryCochain p N c - coordinateCarryLinear p N c := by
  apply Subtype.ext
  funext σ
  rw [joinCoboundary_apply]
  simp only [Submodule.coe_sub,Pi.sub_apply,characterCarryCochain_apply,
    coordinateCarryLinear]
  simp [Fin.sum_univ_succ,characterCoordinatePrimitive,OrderedJoinFace.delete]
  have h := characterCarry_coboundary p c (σ.colors 0) (σ.colors 1) (σ.colors 2)
  simpa only [sub_eq_add_neg,add_assoc] using h

/-- Character carry factors are actual cocycles. -/
theorem characterCarryCochain_closed (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N 2 (characterCarryCochain p N c)=0 :=
  vertexCarry_closed p N (I → ZMod p) (carryCharacter p c) (characterVertexLabel p N c)

/-- Coordinate-linear carry factors are actual cocycles. -/
theorem coordinateCarryLinear_closed (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N 2 (coordinateCarryLinear p N c)=0 := by
  apply Subtype.ext
  funext σ
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ,coordinateCarryLinear,OrderedJoinFace.delete]
  norm_num [Fin.succAbove]
  have h : (∑i,c i*(carry p (σ.colors 1 i) (σ.colors 2 i) (σ.colors 3 i) -
      carry p (σ.colors 0 i) (σ.colors 2 i) (σ.colors 3 i) +
      carry p (σ.colors 0 i) (σ.colors 1 i) (σ.colors 3 i) -
      carry p (σ.colors 0 i) (σ.colors 1 i) (σ.colors 2 i)))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [carry_cocycle,mul_zero]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  linear_combination h

/-- The actual ordered product of a finite character family. -/
def characterCarryFamily (p N M : ℕ) [Fact p.Prime] (c : Fin M → I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N (2*M) :=
  uniformCupFamily (ZMod p) (I → ZMod p) N 1 M (fun a => characterCarryCochain p N (c a))

/-- An explicit primitive replacing every character factor by its
coordinate-linear combination, in the same fixed cup-product order. -/
def characterCoordinateFamilyPrimitive (p N M : ℕ) [Fact p.Prime]
    (c : Fin (M+1) → I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N (2*M+1) :=
  uniformCupFamilyPrimitive (ZMod p) (I → ZMod p) N 1 M
    (fun a => characterCarryCochain p N (c a))
    (fun a => coordinateCarryLinear p N (c a))
    (fun a => characterCoordinatePrimitive p N (c a))

variable [LinearOrder I]

/-- Exact character-product transgression in the original ordered complex. -/
theorem characterCoordinateFamilyPrimitive_coboundary (p N M : ℕ) [Fact p.Prime]
    (c : Fin (M+1) → I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N (2*M+1)
      (characterCoordinateFamilyPrimitive p N M c) =
    cochainDegreeEquiv (ZMod p) (I → ZMod p) N (by omega : 2*(M+1)=2*M+1+1)
      (characterCarryFamily p N (M+1) c - coordinateCarryCochain p (M+1) N c) := by
  rw [coordinateCarryCochain_eq_uniformCupFamily]
  exact uniformCupFamilyPrimitive_coboundary (ZMod p) (I → ZMod p) N 1 M
    (fun a => characterCarryCochain p N (c a))
    (fun a => coordinateCarryLinear p N (c a))
    (fun a => characterCoordinatePrimitive p N (c a))
    (fun a => characterCoordinatePrimitive_coboundary p N (c a))
    (fun a => characterCarryCochain_closed p N (c a))
    (fun a => coordinateCarryLinear_closed p N (c a))

end AsymptoticSierksma
