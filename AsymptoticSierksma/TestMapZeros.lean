module
public import AsymptoticSierksma.ContinuousTestMap

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]

/-- The weights coordinate forces every color weight to be exactly the reciprocal
of the number of colors; the remaining coordinates force common f-images. -/
theorem geometricTestMap_zero_iff (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    geometricTestMap I C D f z = 0 ↔
      (∀ c, colorMass I C z c = 1 / (Fintype.card C : ℝ)) ∧
      ∀ c d, f (colorPoint I C z c) = f (colorPoint I C z d) := by
  rw [geometricTestMap, centerValues_eq_zero_iff]
  have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    have hw (c d : C) : colorMass I C z c = colorMass I C z d := by
      have hh := congrFun (h c d) none
      simpa only [deletedJoinTestValues, parameterTestValues, deletedJoinToParameters,
        augmentedValue, mul_one] using hh
    have hweight (c : C) : colorMass I C z c = 1 / (Fintype.card C : ℝ) := by
      have hs := sum_colorMass I C z
      simp_rw [fun d => hw d c] at hs
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      apply (eq_div_iff hn).mpr
      nlinarith [hs]
    refine ⟨hweight, ?_⟩
    intro c d
    funext j
    have hh := congrFun (h c d) (some j)
    change colorMass I C z c * f (colorPoint I C z c) j =
      colorMass I C z d * f (colorPoint I C z d) j at hh
    rw [hweight c, hweight d] at hh
    exact mul_left_cancel₀ (one_div_ne_zero hn) hh
  · rintro ⟨hw,hf⟩ c d
    funext j
    cases j with
    | none => change colorMass I C z c * 1 = colorMass I C z d * 1; rw [hw c, hw d]
    | some j =>
        change colorMass I C z c * f (colorPoint I C z c) j =
          colorMass I C z d * f (colorPoint I C z d) j
        rw [hw c, hw d, hf c d]

/-- Every zero in a closed coloring facet gives points in exactly its
prescribed original-label faces. Unused vertices do not require perturbation. -/
theorem successfulColoring_of_facet_zero (f : RealSimplex I → D → ℝ) (w : I → C)
    (z : DeletedJoin I C) (hz : InColoringFacet I C w z)
    (hzero : geometricTestMap I C D f z = 0) : SuccessfulColoring I C f w := by
  obtain ⟨hw,hf⟩ := (geometricTestMap_zero_iff I C D f z).mp hzero
  refine ⟨colorPoint I C z, ?_, hf⟩
  intro c i hi
  have he := colorMass_mul_colorPoint I C z c i
  rw [hz i c hi] at he
  have hn : colorMass I C z c ≠ 0 := by
    rw [hw c]
    exact one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := C))
  exact (mul_eq_zero.mp he).resolve_left hn

/-- Equal positive weights for all colors. -/
def uniformColorWeights : RealSimplex C :=
  ⟨fun _ => 1 / (Fintype.card C : ℝ), by
    constructor
    · intro c; positivity
    · have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [nsmul_eq_mul, hn]⟩

/-- Actual successful face witnesses supply a zero in the associated closed facet. -/
theorem exists_facet_zero_of_successfulColoring (f : RealSimplex I → D → ℝ) (w : I → C)
    (h : SuccessfulColoring I C f w) :
    ∃ z : DeletedJoin I C, InColoringFacet I C w z ∧ geometricTestMap I C D f z = 0 := by
  classical
  obtain ⟨x,hx,hf⟩ := h
  let v : DeletedJoinParameters I C := ⟨(uniformColorWeights C, x), by
    intro i c d hcd
    by_cases hc : w i = c
    · have hd : w i ≠ d := by rw [hc]; exact hcd
      simp only [hx d i hd, mul_zero]
    · simp only [hx c i hc, mul_zero, zero_mul]⟩
  refine ⟨parametersToDeletedJoin I C v, ?_, ?_⟩
  · intro i c hc
    change (1 / (Fintype.card C : ℝ)) * (x c).val i = 0
    rw [hx c i hc, mul_zero]
  · rw [geometricTestMap, deletedJoinTestValues_parameters, centerValues_eq_zero_iff]
    intro c d
    funext j
    cases j with
    | none => rfl
    | some j =>
        change (1 / (Fintype.card C : ℝ)) * f (x c) j =
          (1 / (Fintype.card C : ℝ)) * f (x d) j
        rw [hf c d]

/-- Exact geometric support criterion, valid for every map and in particular
for arbitrary continuous, nongeneric maps on the original simplex. -/
theorem facet_contains_zero_iff_successfulColoring (f : RealSimplex I → D → ℝ) (w : I → C) :
    (∃ z : DeletedJoin I C, InColoringFacet I C w z ∧ geometricTestMap I C D f z = 0) ↔
      SuccessfulColoring I C f w := by
  constructor
  · rintro ⟨z,hz,hzero⟩
    exact successfulColoring_of_facet_zero I C D f w z hz hzero
  · exact exists_facet_zero_of_successfulColoring I C D f w

end AsymptoticSierksma
