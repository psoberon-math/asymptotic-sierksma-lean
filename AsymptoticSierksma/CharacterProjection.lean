module
public import AsymptoticSierksma.TestMapEquivariance
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Concrete complex projection onto a character plane. The negative
exponent gives rotation through `−2πχ(t)/p` under color translation by `t`. -/
def characterProjection (p : ℕ) [NeZero p] {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) : ℂ :=
  ∑ x, (g x : ℂ) * ZMod.stdAddChar (-(χ x))

@[fun_prop]
theorem continuous_characterProjection (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G] (χ : G →+ ZMod p) :
    Continuous (characterProjection p χ) := by
  unfold characterProjection
  fun_prop

/-- Exact character equivariance, derived by finite reindexing. -/
theorem characterProjection_translate (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) (t : G) :
    characterProjection p χ (fun x=>g (x-t)) =
      ZMod.stdAddChar (-(χ t)) * characterProjection p χ g := by
  unfold characterProjection
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x=> (g (x-t) : ℂ) * ZMod.stdAddChar (-(χ x)))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,map_add,neg_add,AddChar.map_add_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Standard additive character values have exactly unit norm. -/
theorem norm_stdAddChar (p : ℕ) [NeZero p] (x : ZMod p) :
    ‖ZMod.stdAddChar x‖=1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem stdAddChar_ne_zero (p : ℕ) [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x≠0 := by
  intro h
  have hn := norm_stdAddChar p x
  rw [h,norm_zero] at hn
  norm_num at hn

/-- Projection nonvanishing is invariant under the entire source group,
even when the character has a nontrivial kernel. -/
theorem characterProjection_translate_ne_zero_iff (p : ℕ) [NeZero p]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G →+ ZMod p) (g : G → ℝ) (t : G) :
    characterProjection p χ (fun x=>g (x-t))≠0 ↔ characterProjection p χ g≠0 := by
  rw [characterProjection_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero p _)

/-- Radial normalization into the genuine complex unit circle. -/
def normalizeComplex (z : ℂ) (hz : z≠0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_ne_zero_iff.mpr hz]⟩

@[fun_prop]
theorem continuous_normalizeComplex :
    Continuous (fun z : {z : ℂ // z≠0}=>normalizeComplex z.val z.property) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    (fun z=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

/-- Radial normalization intertwines the actual circle rotation action. -/
theorem normalizeComplex_mul (a : Circle) (z : ℂ) (hz : z≠0)
    (haz : (a : ℂ)*z≠0) :
    normalizeComplex ((a : ℂ)*z) haz = a * normalizeComplex z hz := by
  apply Circle.ext
  change (a : ℂ)*z / (‖(a : ℂ)*z‖ : ℂ) = (a : ℂ)*(z / (‖z‖ : ℂ))
  rw [norm_mul,Circle.norm_coe,one_mul]
  ring

section GeometricProjection
variable (p : ℕ) [NeZero p] (I G D : Type*)
    [Fintype I] [Fintype G] [AddCommGroup G] [Nonempty I]

/-- An actual character component of the actual continuous geometric test map. -/
def geometricCharacterComponent (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (z : DeletedJoin I G) : ℂ :=
  characterProjection p χ (fun x=>geometricTestMap I G D f z x j)

@[fun_prop]
theorem continuous_geometricCharacterComponent (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    Continuous (geometricCharacterComponent p I G D f χ j) := by
  apply (continuous_characterProjection p χ).comp
  apply continuous_pi
  intro x
  exact (continuous_apply j).comp ((continuous_apply x).comp (continuous_geometricTestMap I G D f hf))

/-- A nonzero character component defines a genuine invariant open subset. -/
def characterComponentOpen (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) : Set (DeletedJoin I G) :=
  {z | geometricCharacterComponent p I G D f χ j z≠0}

theorem isOpen_characterComponentOpen (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    IsOpen (characterComponentOpen p I G D f χ j) :=
  isOpen_ne_fun (continuous_geometricCharacterComponent p I G D f hf χ j) continuous_const

/-- The local map transforms through exactly the chosen character. -/
theorem geometricCharacterComponent_translate (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G) (z : DeletedJoin I G) :
    geometricCharacterComponent p I G D f χ j (permuteDeletedJoin I G (Equiv.addRight t) z) =
      ZMod.stdAddChar (-(χ t)) * geometricCharacterComponent p I G D f χ j z := by
  unfold geometricCharacterComponent
  rw [geometricTestMap_permute]
  simpa only [Equiv.addRight_symm_apply,← sub_eq_add_neg] using
    characterProjection_translate p χ (fun x=>geometricTestMap I G D f z x j) t

theorem characterComponentOpen_translate_iff (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G) (z : DeletedJoin I G) :
    permuteDeletedJoin I G (Equiv.addRight t) z∈characterComponentOpen p I G D f χ j ↔
      z∈characterComponentOpen p I G D f χ j := by
  change geometricCharacterComponent p I G D f χ j _≠0 ↔ _
  rw [geometricCharacterComponent_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero p _)

/-- Normalize only where this actual character component is nonzero. -/
def localCharacterCircleMap (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) :
    characterComponentOpen p I G D f χ j → Circle :=
  fun z=>normalizeComplex (geometricCharacterComponent p I G D f χ j z.val) z.property

theorem continuous_localCharacterCircleMap (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) (χ : G →+ ZMod p) (j : Option D) :
    Continuous (localCharacterCircleMap p I G D f χ j) :=
  continuous_normalizeComplex.comp
    (((continuous_geometricCharacterComponent p I G D f hf χ j).comp continuous_subtype_val).subtype_mk (fun z=>z.property))

/-- Exact equivariance of the normalized local character target. -/
theorem localCharacterCircleMap_translate (f : RealSimplex I → D → ℝ)
    (χ : G →+ ZMod p) (j : Option D) (t : G)
    (z : characterComponentOpen p I G D f χ j) :
    localCharacterCircleMap p I G D f χ j
      ⟨permuteDeletedJoin I G (Equiv.addRight t) z.val,
        (characterComponentOpen_translate_iff p I G D f χ j t z.val).mpr z.property⟩ =
      ZMod.toCircle (-(χ t)) * localCharacterCircleMap p I G D f χ j z := by
  apply Circle.ext
  change geometricCharacterComponent p I G D f χ j _ /
    (‖geometricCharacterComponent p I G D f χ j _‖ : ℂ) =
      (ZMod.toCircle (-(χ t)) : ℂ) *
        (geometricCharacterComponent p I G D f χ j z.val /
          (‖geometricCharacterComponent p I G D f χ j z.val‖ : ℂ))
  rw [geometricCharacterComponent_translate,norm_mul,norm_stdAddChar,one_mul]
  rw [ZMod.stdAddChar_apply]
  ring
end GeometricProjection
end AsymptoticSierksma
