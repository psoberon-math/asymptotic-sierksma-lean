module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import AsymptoticSierksma.AffineBoundedCardinality

/-! Independent block translations and their lower-dimensional obstruction. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Finset

section Basic
variable {I C E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]

theorem affineSimplexMap_blockShift (x : I → E) (w : I → C) (t : C → E)
    (u : RealSimplex I) (c : C) (hu : ∀ i, w i ≠ c → u.val i = 0) :
    affineSimplexMap (fun i => x i + t (w i)) u = affineSimplexMap x u + t c := by
  classical
  dsimp [affineSimplexMap]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ i, u.val i • t (w i) = ∑ i, u.val i • t c := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i = c
      · rw [h]
      · simp [hu i h]
    _ = t c := by rw [← Finset.sum_smul, u.property.2, one_smul]

theorem affineSimplexMap_sub_anchor (x : I → E) (u : RealSimplex I) (a : I) :
    affineSimplexMap x u - x a = ∑ i, u.val i • (x i - x a) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, u.property.2,
    one_smul, affineSimplexMap]

end Basic

section Translation
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- All remaining nonanchor labels after one entire color class is removed. -/
abbrev BlockFreeLabels (w : I → C) (a : C → I) (b : C) :=
  {i // w i ≠ b ∧ i ≠ a (w i)}

/-- Translations of all colors except the removed one, extended by zero there. -/
def extendBlockTranslation {E : Type*} [Zero E] (b : C) (t : {c : C // c ≠ b} → E)
    (c : C) : E := if h : c ≠ b then t ⟨c,h⟩ else 0

@[simp]
theorem extendBlockTranslation_apply {E : Type*} [Zero E] (b : C)
    (t : {c : C // c ≠ b} → E) (c : {c : C // c ≠ b}) :
    extendBlockTranslation b t c.val = t c := by
  simp [extendBlockTranslation, c.property]

/-- Common-point coordinates minus the independent within-block directions. -/
def blockTranslationLinear (d : ℕ) (x : I → Fin d → ℝ) (w : I → C)
    (a : C → I) (b : C) :
    ((Fin d → ℝ) × (BlockFreeLabels w a b → ℝ)) →ₗ[ℝ]
      ({c : C // c ≠ b} → Fin d → ℝ) where
  toFun z c := z.1 - ∑ j, z.2 j •
    (if w j.val = c.val then x j.val - x (a c.val) else 0)
  map_add' u v := by
    funext c
    change u.1 + v.1 - (∑ j, (u.2 j + v.2 j) • _) =
      (u.1 - ∑ j, u.2 j • _) + (v.1 - ∑ j, v.2 j • _)
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    funext c
    change r • u.1 - (∑ j, (r * u.2 j) • _) = r • (u.1 - ∑ j, u.2 j • _)
    simp only [smul_sub, Finset.smul_sum, mul_smul]

/-- The coefficient data of actual simplex witnesses supply a preimage under
the obstruction map; no affine general-position hypothesis is assumed. -/
theorem blockTranslationLinear_of_success (d : ℕ) (x : I → Fin d → ℝ)
    (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) (b : C)
    (t : {c : C // c ≠ b} → Fin d → ℝ) [Nonempty C]
    (hs : SuccessfulColoring I C
      (affineSimplexMap (fun i => x i + extendBlockTranslation b t (w i))) w) :
    (fun c : {c : C // c ≠ b} => t c + x (a c.val)) ∈
      LinearMap.range (blockTranslationLinear d x w a b) := by
  classical
  obtain ⟨u,hu,he⟩ := hs
  let c₀ : C := Classical.choice inferInstance
  let y := affineSimplexMap (fun i => x i + extendBlockTranslation b t (w i)) (u c₀)
  let β : BlockFreeLabels w a b → ℝ := fun j => (u (w j.val)).val j.val
  refine ⟨(y,β),?_⟩
  ext c k
  have hcenter : (∑ j : BlockFreeLabels w a b, β j •
      (if w j.val = c.val then x j.val - x (a c.val) else 0)) =
      affineSimplexMap x (u c.val) - x (a c.val) := by
    rw [affineSimplexMap_sub_anchor]
    calc
      _ = ∑ j : BlockFreeLabels w a b, (u c.val).val j.val •
          (x j.val - x (a c.val)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : w j.val = c.val
        · simp [β,hj]
        · simp [hj,hu c.val j.val hj]
      _ = ∑ i : I, (u c.val).val i • (x i - x (a c.val)) := by
        have hsum := Finset.sum_subtype (p := fun i => w i ≠ b ∧ i ≠ a (w i))
          (F := inferInstance) (Finset.univ.filter
          (fun i => w i ≠ b ∧ i ≠ a (w i))) (by simp)
          (fun i => (u c.val).val i • (x i - x (a c.val)))
        refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
        by_cases hwi : w i = c.val
        · have hb : w i ≠ b := hwi ▸ c.property
          have hai : i = a c.val := by simpa [hwi] using not_not.mp (hi hb)
          simp [hai]
        · simp [hu c.val i hwi]
  have hcommon : y = affineSimplexMap x (u c.val) + t c := by
    dsimp [y]
    rw [he c₀ c.val, affineSimplexMap_blockShift x w _ (u c.val) c.val (hu c.val),
      extendBlockTranslation_apply]
  change (y - ∑ j : BlockFreeLabels w a b, β j •
    (if w j.val = c.val then x j.val - x (a c.val) else 0)) k = _
  rw [hcenter,hcommon]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end Translation
end AsymptoticSierksma
