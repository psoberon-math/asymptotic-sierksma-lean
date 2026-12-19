module
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section Geometry
variable (I C : Type*) [Fintype I] [Fintype C]

/-- The ordinary real simplex on the original vertex labels. -/
abbrev RealSimplex := stdSimplex ℝ I

/-- Barycentric realization of the ordered deleted join. A position can carry
positive weight in at most one color. Zero weights retain every incident face. -/
abbrev DeletedJoin := {z : RealSimplex (I × C) //
  ∀ i c d, c ≠ d → z.val (i,c) * z.val (i,d) = 0}

/-- Join coordinates before identifying the irrelevant points in zero-weight
color factors. -/
abbrev JoinParameters := RealSimplex C × (C → RealSimplex I)

def JoinAdmissible (v : JoinParameters I C) : Prop :=
  ∀ i c d, c ≠ d →
    (v.1.val c * (v.2 c).val i) * (v.1.val d * (v.2 d).val i) = 0

abbrev DeletedJoinParameters := {v : JoinParameters I C // JoinAdmissible I C v}

/-- Forget zero-weight choices, obtaining actual barycentric coordinates. -/
def parametersToDeletedJoin (v : DeletedJoinParameters I C) : DeletedJoin I C :=
  ⟨⟨fun ic => v.val.1.val ic.2 * (v.val.2 ic.2).val ic.1, by
    constructor
    · intro ic
      exact mul_nonneg (v.val.1.property.1 ic.2) ((v.val.2 ic.2).property.1 ic.1)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun c => (v.val.2 c).property.2, mul_one]
      exact v.val.1.property.2⟩, v.property⟩

/-- Total barycentric weight carried by a color. -/
def colorMass (z : DeletedJoin I C) (c : C) : ℝ := ∑ i : I, z.val.val (i,c)

theorem colorMass_nonneg (z : DeletedJoin I C) (c : C) : 0 ≤ colorMass I C z c :=
  Finset.sum_nonneg (fun i _ => z.val.property.1 (i,c))

theorem sum_colorMass (z : DeletedJoin I C) : (∑ c : C, colorMass I C z c) = 1 := by
  simp only [colorMass]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact z.val.property.2

theorem colorMass_parameters (v : DeletedJoinParameters I C) (c : C) :
    colorMass I C (parametersToDeletedJoin I C v) c = v.val.1.val c := by
  simp only [colorMass, parametersToDeletedJoin]
  rw [← Finset.mul_sum, (v.val.2 c).property.2, mul_one]

theorem coordinate_zero_of_colorMass_zero (z : DeletedJoin I C) (c : C)
    (h : colorMass I C z c = 0) (i : I) : z.val.val (i,c) = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => z.val.property.1 (j,c))).mp h i (by simp)

variable [Nonempty I]

/-- The simplex point of a positive-weight color. -/
def normalizedColorPoint (z : DeletedJoin I C) (c : C) (hc : colorMass I C z c ≠ 0) :
    RealSimplex I :=
  ⟨fun i => z.val.val (i,c) / colorMass I C z c, by
    constructor
    · intro i
      exact div_nonneg (z.val.property.1 (i,c)) (colorMass_nonneg I C z c)
    · rw [← Finset.sum_div]
      exact div_self hc⟩

/-- Choices at zero-weight colors are harmless and can use any original vertex. -/
def colorPoint (z : DeletedJoin I C) (c : C) : RealSimplex I := by
  classical
  exact if hc : colorMass I C z c = 0 then
    ⟨Pi.single (Classical.choice ‹Nonempty I›) 1, single_mem_stdSimplex ℝ _⟩
  else normalizedColorPoint I C z c hc

theorem colorMass_mul_colorPoint (z : DeletedJoin I C) (c : C) (i : I) :
    colorMass I C z c * (colorPoint I C z c).val i = z.val.val (i,c) := by
  by_cases hc : colorMass I C z c = 0
  · rw [hc, zero_mul, coordinate_zero_of_colorMass_zero I C z c hc i]
  · simp only [colorPoint, dif_neg hc, normalizedColorPoint]
    exact mul_div_cancel₀ _ hc

/-- Canonical parameters recover every point of the barycentric deleted join. -/
def deletedJoinToParameters (z : DeletedJoin I C) : DeletedJoinParameters I C :=
  ⟨(⟨colorMass I C z, colorMass_nonneg I C z, sum_colorMass I C z⟩,
    colorPoint I C z), by
    intro i c d hcd
    change (colorMass I C z c * (colorPoint I C z c).val i) *
      (colorMass I C z d * (colorPoint I C z d).val i) = 0
    rw [colorMass_mul_colorPoint, colorMass_mul_colorPoint]
    exact z.property i c d hcd⟩

@[simp]
theorem parametersToDeletedJoin_rightInverse (z : DeletedJoin I C) :
    parametersToDeletedJoin I C (deletedJoinToParameters I C z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext ic
  exact colorMass_mul_colorPoint I C z ic.2 ic.1

theorem parametersToDeletedJoin_surjective : Function.Surjective (parametersToDeletedJoin I C) :=
  fun z => ⟨deletedJoinToParameters I C z, parametersToDeletedJoin_rightInverse I C z⟩

/-- A full coloring succeeds precisely when its prescribed original-label
faces have a common image point. Boundary points and unused vertices are allowed. -/
def SuccessfulColoring {D : Type*} (f : RealSimplex I → D) (w : I → C) : Prop :=
  ∃ x : C → RealSimplex I,
    (∀ c i, w i ≠ c → (x c).val i = 0) ∧ ∀ c d, f (x c) = f (x d)

/-- The closed facet attached to a full coloring, including all its faces. -/
def InColoringFacet (w : I → C) (z : DeletedJoin I C) : Prop :=
  ∀ i c, w i ≠ c → z.val.val (i,c) = 0

/-- Success forces all blocks to be nonempty, without a genericity condition. -/
theorem SuccessfulColoring.surjective {D : Type*} {f : RealSimplex I → D}
    {w : I → C} (h : SuccessfulColoring I C f w) : Function.Surjective w := by
  classical
  obtain ⟨x, hx, _⟩ := h
  intro c
  by_contra hc
  have hz : ∀ i, (x c).val i = 0 := fun i => hx c i (by
    intro he; exact hc ⟨i,he⟩)
  have hs := (x c).property.2
  simp only [hz, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

/-- Relabeling colors preserves the actual geometric success condition. -/
theorem SuccessfulColoring.relabel {D : Type*} {f : RealSimplex I → D}
    {w : I → C} (h : SuccessfulColoring I C f w) (e : Equiv.Perm C) :
    SuccessfulColoring I C f (fun i => e (w i)) := by
  obtain ⟨x,hx,hf⟩ := h
  refine ⟨fun c => x (e.symm c), ?_, fun c d => hf _ _⟩
  intro c i hi
  exact hx _ i (fun he => hi ((congrArg e he).trans (e.apply_symm_apply c)))

end Geometry
section Topology
variable (I C : Type*) [Fintype I] [Fintype C]

@[fun_prop]
theorem continuous_simplex_coordinate (i : I) :
    Continuous (fun x : RealSimplex I => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem isClosed_joinAdmissible : IsClosed {v : JoinParameters I C | JoinAdmissible I C v} := by
  simp only [JoinAdmissible, Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun c =>
    isClosed_iInter fun d => isClosed_iInter fun _h => ?_
  exact isClosed_eq (show Continuous (fun v : JoinParameters I C =>
    (v.1.val c * (v.2 c).val i) * (v.1.val d * (v.2 d).val i)) by
      exact ((continuous_simplex_coordinate C c).comp continuous_fst |>.mul
        ((continuous_simplex_coordinate I i).comp ((continuous_apply c).comp continuous_snd))).mul
        ((continuous_simplex_coordinate C d).comp continuous_fst |>.mul
          ((continuous_simplex_coordinate I i).comp ((continuous_apply d).comp continuous_snd))))
    continuous_const

instance : CompactSpace (DeletedJoinParameters I C) :=
  isCompact_iff_compactSpace.mp (isClosed_joinAdmissible I C).isCompact

theorem continuous_parametersToDeletedJoin : Continuous (parametersToDeletedJoin I C) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ic
  change Continuous (fun v : DeletedJoinParameters I C =>
    v.val.1.val ic.2 * (v.val.2 ic.2).val ic.1)
  exact ((continuous_simplex_coordinate C ic.2).comp
    (continuous_fst.comp continuous_subtype_val)).mul
    ((continuous_simplex_coordinate I ic.1).comp
      ((continuous_apply ic.2).comp (continuous_snd.comp continuous_subtype_val)))

variable [Nonempty I]

theorem quotientMap_parametersToDeletedJoin :
    Topology.IsQuotientMap (parametersToDeletedJoin I C) :=
  .of_surjective_continuous (parametersToDeletedJoin_surjective I C)
    (continuous_parametersToDeletedJoin I C)

end Topology

end AsymptoticSierksma
