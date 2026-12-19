module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-! The quantitative boundary separation used by the fixed-direction disk.
The estimates are independent of the number of disk simplices and remain
valid under any color shift preserving the orbitwise separation scores. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace AsymptoticSierksma

/-- A nonpositive score against a nearby disk vertex bounds the score
against the actual boundary direction by mesh times the test-map norm. -/
theorem affineDisk_boundary_vertex_estimate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v y : E) (M ε : ℝ) (hM : ‖a‖≤M) (hε : ‖y-v‖≤ε)
    (hscore : ⟪a,v⟫_ℝ ≤ 0) : ⟪a,y⟫_ℝ ≤ M*ε := by
  have hM0 : 0≤M := (norm_nonneg a).trans hM
  have hε0 : 0≤ε := (norm_nonneg (y-v)).trans hε
  have hCS := real_inner_le_norm a (y-v)
  rw [inner_sub_right] at hCS
  have hmul := mul_le_mul hM hε (norm_nonneg (y-v)) hM0
  linarith

/-- The same separation bound holds on every simplex, including boundary
points on several simplices, by its actual nonnegative barycentric weights. -/
theorem affineDisk_boundary_section_estimate {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (a v : I→E) (weight : I→ℝ) (y : E) (M ε : ℝ)
    (hweight : ∀i∈s,0≤weight i) (hsum : ∑i∈s,weight i=1)
    (hM : ∀i∈s,‖a i‖≤M) (hε : ∀i∈s,‖y-v i‖≤ε)
    (hscore : ∀i∈s,⟪a i,v i⟫_ℝ ≤ 0) :
    ⟪∑i∈s,weight i • a i,y⟫_ℝ ≤ M*ε := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  calc
    _ ≤ ∑i∈s,weight i*(M*ε) := Finset.sum_le_sum (fun i hi=>
      mul_le_mul_of_nonneg_left
        (affineDisk_boundary_vertex_estimate (a i) (v i) y M ε
          (hM i hi) (hε i hi) (hscore i hi)) (hweight i hi))
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

/-- Strict boundary separation makes the straight homotopy from the test
section to the inward unit direction nonzero at every time, including both endpoints. -/
theorem affineDisk_inward_homotopy_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a y : E) (hy : ‖y‖=1) (hsep : ⟪a,y⟫_ℝ < ‖a‖)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (1-t) • a + t • (-y)≠0 := by
  intro hz
  have heq : (1-t) • a=t • y := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using hz
  have hn := congrArg norm heq
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1,hy,mul_one] at hn
  have hi := congrArg (fun z=>⟪z,y⟫_ℝ) heq
  simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,hy,one_pow,mul_one] at hi
  have hlt : t<1 := by
    by_contra h
    have he : t=1 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    norm_num at hn
  nlinarith

/-- The mesh-size condition in the manuscript supplies strict separation. -/
theorem affineDisk_boundary_homotopy_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a y : E) (δ M ε : ℝ) (hy : ‖y‖=1)
    (hmin : δ≤‖a‖) (hmesh : M*ε<δ) (hscore : ⟪a,y⟫_ℝ ≤ M*ε)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (1-t) • a+t • (-y)≠0 :=
  affineDisk_inward_homotopy_ne_zero a y hy (lt_of_le_of_lt hscore (hmesh.trans_le hmin)) t ht

end AsymptoticSierksma
