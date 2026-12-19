module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import AsymptoticSierksma.CharacterProduct

@[expose] public section

/-!
# Actual Fourier coordinates of the color representation

The character values below are the standard complex roots of unity evaluated
on the dot product. Orthogonality gives exact finite Fourier inversion. Thus
the mean-zero regular representation is detected by the nontrivial characters;
for real vectors it suffices to choose one member of each inverse pair. At two
the same coordinates are the actual real sign sums.
-/

noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual standard character of an elementary abelian color group. -/
def vectorCharacter (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) : ℂ :=
  ZMod.stdAddChar (∑ i, c i*x i)

@[simp] theorem vectorCharacter_zero (p k : ℕ) [NeZero p] (x : Fin k → ZMod p) :
    vectorCharacter p k 0 x=1 := by simp [vectorCharacter]

@[simp] theorem vectorCharacter_at_zero (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    vectorCharacter p k c 0=1 := by simp [vectorCharacter]

theorem vectorCharacter_add (p k : ℕ) [NeZero p] (c x y : Fin k → ZMod p) :
    vectorCharacter p k c (x+y)=vectorCharacter p k c x*vectorCharacter p k c y := by
  simp [vectorCharacter,mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem vectorCharacter_symm (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorCharacter p k c x=vectorCharacter p k x c := by
  simp [vectorCharacter,mul_comm]

def vectorAddChar (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    AddChar (Fin k → ZMod p) ℂ where
  toFun := vectorCharacter p k c
  map_zero_eq_one' := vectorCharacter_at_zero p k c
  map_add_eq_mul' := vectorCharacter_add p k c

@[simp] theorem vectorAddChar_apply (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorAddChar p k c x=vectorCharacter p k c x := rfl

theorem vectorAddChar_ne_one (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) (hc : c≠0) :
    vectorAddChar p k c≠1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i≠0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  intro he
  have hx := congrArg (fun ψ : AddChar (Fin k → ZMod p) ℂ => ψ (Pi.single i 1)) he
  have hval : vectorAddChar p k c (Pi.single i 1)=ZMod.stdAddChar (c i) := by
    simp [vectorAddChar,vectorCharacter,Pi.single_apply]
  rw [hval] at hx
  change ZMod.stdAddChar (c i)=1 at hx
  have hz : ZMod.stdAddChar (0 : ZMod p)=1 := AddChar.map_zero_eq_one _
  exact hi (ZMod.injective_stdAddChar (hx.trans hz.symm))

/-- Orthogonality for the actual dot-product characters, over every positive modulus. -/
theorem sum_vectorCharacter (p k : ℕ) [NeZero p] (c : Fin k → ZMod p) :
    (∑ x : Fin k → ZMod p, vectorCharacter p k c x) =
      if c=0 then ((p^k:ℕ):ℂ) else 0 := by
  classical
  by_cases hc : c=0
  · simp [hc]
  · rw [ite_eq_right hc]
    simpa only [vectorAddChar_apply] using AddChar.sum_eq_zero_of_ne_one (vectorAddChar_ne_one p k c hc)

/-- Orthogonality in the dual variable uses the symmetry of the dot product. -/
theorem sum_vectorCharacter_dual (p k : ℕ) [NeZero p] (x : Fin k → ZMod p) :
    (∑ c : Fin k → ZMod p, vectorCharacter p k c x) =
      if x=0 then ((p^k:ℕ):ℂ) else 0 := by
  simp_rw [vectorCharacter_symm p k]
  exact sum_vectorCharacter p k x

/-- Fourier coefficients of a real color-coordinate vector, with positive exponent. -/
def characterFourier (p k : ℕ) [NeZero p] (c : Fin k → ZMod p)
    (g : (Fin k → ZMod p) → ℝ) : ℂ :=
  ∑ x, (g x:ℂ)*vectorCharacter p k c x

/-- Exact unnormalized inversion of the actual character coefficient family. -/
theorem characterFourier_inversion (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (y : Fin k → ZMod p) :
    (∑ c, characterFourier p k c g*vectorCharacter p k c (-y)) =
      (p^k:ℕ)*(g y:ℂ) := by
  classical
  unfold characterFourier
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←vectorCharacter_add,←Finset.mul_sum,sum_vectorCharacter_dual]
  have he (x : Fin k → ZMod p) : x + -y=0 ↔ x=y := add_neg_eq_zero
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- Vanishing of the mean and all nontrivial Fourier coordinates forces zero. -/
theorem characterFourier_zero_of_all_nontrivial (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (hmean : ∑ x,g x=0)
    (hzero : ∀ c : Fin k → ZMod p, c≠0 → characterFourier p k c g=0) : g=0 := by
  have hall (c : Fin k → ZMod p) : characterFourier p k c g=0 := by
    by_cases hc : c=0
    · subst c
      simpa [characterFourier,←Complex.ofReal_sum] using congrArg Complex.ofReal hmean
    · exact hzero c hc
  funext y
  have he := characterFourier_inversion p k g y
  simp only [hall,zero_mul,Finset.sum_const_zero] at he
  have hcard : ((p^k:ℕ):ℂ)≠0 := by exact_mod_cast pow_ne_zero k (NeZero.ne p)
  have hy : (g y:ℂ)=0 := (mul_eq_zero.mp he.symm).resolve_left hcard
  exact_mod_cast hy

/-- Every nonzero augmentation vector has a nonzero nontrivial character coordinate. -/
theorem exists_characterFourier_ne_zero (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ c : Fin k → ZMod p, c≠0 ∧ characterFourier p k c g≠0 := by
  by_contra h
  push Not at h
  exact hg (characterFourier_zero_of_all_nontrivial p k g hmean h)

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Negating the character label conjugates its value. -/
theorem vectorCharacter_neg (p k : ℕ) [NeZero p] (c x : Fin k → ZMod p) :
    vectorCharacter p k (-c) x=star (vectorCharacter p k c x) := by
  unfold vectorCharacter
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hc : 0 < ringChar (ZMod p) := by simpa only [ZMod.ringChar_zmod_n] using NeZero.pos p
  exact (AddChar.starComp_apply (φ := ZMod.stdAddChar) hc (∑ i,c i*x i)).symm

/-- In a real color vector the two inverse-character Fourier coefficients
are conjugate, so either member of a pair detects the same nonvanishing. -/
theorem characterFourier_neg (p k : ℕ) [NeZero p] (c : Fin k → ZMod p)
    (g : (Fin k → ZMod p) → ℝ) :
    characterFourier p k (-c) g=star (characterFourier p k c g) := by
  simp [characterFourier,vectorCharacter_neg]

/-- The zero character is exactly the mean coordinate. -/
@[simp] theorem characterFourier_zero (p k : ℕ) [NeZero p]
    (g : (Fin k → ZMod p) → ℝ) : characterFourier p k 0 g=(∑ x,g x:ℝ) := by
  simp [characterFourier]

/-- The selected half-range of actual inverse-character pairs detects every
nonzero real augmentation vector. -/
theorem exists_half_characterFourier_ne_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (g : (Fin k → ZMod (2*a+1)) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ u : CharacterIndex (2*a+1) k a,
      characterFourier (2*a+1) k (characterVector (2*a+1) k a u) g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_characterFourier_ne_zero (2*a+1) k g hmean hg
  obtain ⟨u,hu⟩ := odd_character_representative a k c hc
  refine ⟨u,?_⟩
  rcases hu with hu | hu
  · rwa [hu]
  · rw [hu,characterFourier_neg]
    exact star_ne_zero.mpr hfourier

/-- The standard character at two is the actual real sign. -/
theorem stdAddChar_two (x : ZMod 2) : ZMod.stdAddChar x=((-1:ℝ)^x.val:ℝ) := by
  have hone : ZMod.stdAddChar (1:ZMod 2)=(-1:ℂ) := by
    have hsq : ZMod.stdAddChar (1:ZMod 2)*ZMod.stdAddChar (1:ZMod 2)=1 := by
      rw [←AddChar.map_add_eq_mul]
      change ZMod.stdAddChar (0:ZMod 2)=1
      exact AddChar.map_zero_eq_one _
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · have hz : ZMod.stdAddChar (0:ZMod 2)=1 := AddChar.map_zero_eq_one _
      have hf := ZMod.injective_stdAddChar (h.trans hz.symm)
      norm_num at hf
    · exact h
  fin_cases x
  · change ZMod.stdAddChar (0:ZMod 2)=(((-1:ℝ)^0):ℂ)
    simp only [AddChar.map_zero_eq_one,pow_zero]
  · change ZMod.stdAddChar (1:ZMod 2)=Complex.ofReal ((-1:ℝ)^(1:ZMod 2).val)
    rw [hone]
    norm_num [ZMod.val_one]

/-- The real sign character of the binary color group. -/
def binaryCharacter (k : ℕ) (c x : Fin k → ZMod 2) : ℝ :=
  (-1)^(∑ i,c i*x i).val

/-- Binary Fourier coordinates are real sign sums. -/
def binaryFourier (k : ℕ) (c : Fin k → ZMod 2)
    (g : (Fin k → ZMod 2) → ℝ) : ℝ := ∑ x,g x*binaryCharacter k c x

@[simp] theorem vectorCharacter_two (k : ℕ) (c x : Fin k → ZMod 2) :
    vectorCharacter 2 k c x=(binaryCharacter k c x:ℂ) :=
  stdAddChar_two _

@[simp] theorem binaryFourier_coe (k : ℕ) (c : Fin k → ZMod 2)
    (g : (Fin k → ZMod 2) → ℝ) :
    (binaryFourier k c g:ℂ)=characterFourier 2 k c g := by
  simp [binaryFourier,characterFourier]

/-- Actual real sign coordinates detect nonzero binary augmentation vectors. -/
theorem exists_binaryFourier_ne_zero (k : ℕ) (g : (Fin k → ZMod 2) → ℝ)
    (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ c : Fin k → ZMod 2, c≠0 ∧ binaryFourier k c g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_characterFourier_ne_zero 2 k g hmean hg
  refine ⟨c,hc,?_⟩
  intro hzero
  apply hfourier
  rw [←binaryFourier_coe,hzero,Complex.ofReal_zero]

/-- The actual enumeration of binary sign lines contains a detecting line. -/
theorem exists_binary_characterIndex_fourier_ne_zero (k : ℕ)
    (g : (Fin k → ZMod 2) → ℝ) (hmean : ∑ x,g x=0) (hg : g≠0) :
    ∃ u : CharacterIndex 2 k 1, binaryFourier k (characterVector 2 k 1 u) g≠0 := by
  obtain ⟨c,hc,hfourier⟩ := exists_binaryFourier_ne_zero k g hmean hg
  obtain ⟨u,hu⟩ := characterVector_surjective_nonzero 2 k c hc
  exact ⟨u,by simpa only [hu] using hfourier⟩

end AsymptoticSierksma
