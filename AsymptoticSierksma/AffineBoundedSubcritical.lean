module
public import AsymptoticSierksma.AffineBoundedDensity
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Subcritical collections of labeled points generically have no common
convex-hull partition. This is the proper-skeleton analogue of the bounded-block
translation argument. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set

section
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

abbrev AllBlockFreeLabels (w : I → C) (a : C → I) := {i // i ≠ a (w i)}

def allBlockTranslationLinear (d : ℕ) (x : I → Fin d → ℝ) (w : I → C)
    (a : C → I) : ((Fin d → ℝ) × (AllBlockFreeLabels w a → ℝ)) →ₗ[ℝ]
      (C → Fin d → ℝ) where
  toFun z c := z.1 - ∑ j, z.2 j • (if w j.val = c then x j.val - x (a c) else 0)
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

theorem allBlockTranslationLinear_of_success (d : ℕ) (x : I → Fin d → ℝ)
    (w : I → C) (a : C → I) (t : C → Fin d → ℝ) [Nonempty C]
    (hs : SuccessfulColoring I C (affineSimplexMap (fun i => x i + t (w i))) w) :
    (fun c => t c + x (a c)) ∈ LinearMap.range (allBlockTranslationLinear d x w a) := by
  classical
  obtain ⟨u,hu,he⟩ := hs
  let c₀ : C := Classical.choice inferInstance
  let y := affineSimplexMap (fun i => x i + t (w i)) (u c₀)
  let β : AllBlockFreeLabels w a → ℝ := fun j => (u (w j.val)).val j.val
  refine ⟨(y,β),?_⟩
  ext c k
  have hcenter : (∑ j : AllBlockFreeLabels w a, β j •
      (if w j.val = c then x j.val - x (a c) else 0)) =
      affineSimplexMap x (u c) - x (a c) := by
    rw [affineSimplexMap_sub_anchor]
    calc
      _ = ∑ j : AllBlockFreeLabels w a, (u c).val j.val • (x j.val - x (a c)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : w j.val = c
        · simp [β,hj]
        · simp [hj,hu c j.val hj]
      _ = ∑ i : I, (u c).val i • (x i - x (a c)) := by
        have hsum := Finset.sum_subtype (p := fun i => i ≠ a (w i))
          (F := inferInstance) (Finset.univ.filter (fun i => i ≠ a (w i))) (by simp)
          (fun i => (u c).val i • (x i - x (a c)))
        refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        by_cases hwi : w i = c
        · have hai : i = a c := by simpa [hwi] using hi
          simp [hai]
        · simp [hu c i hwi]
  have hcommon : y = affineSimplexMap x (u c) + t c := by
    dsimp [y]
    rw [he c₀ c, affineSimplexMap_blockShift x w t (u c) c (hu c)]
  change (y - ∑ j : AllBlockFreeLabels w a, β j •
    (if w j.val = c then x j.val - x (a c) else 0)) k = _
  rw [hcenter,hcommon]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem card_allBlockFreeLabels (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) :
    Fintype.card (AllBlockFreeLabels w a) + Fintype.card C = Fintype.card I := by
  let e : {i // i = a (w i)} ≃ C :=
    { toFun := fun i => w i.val
      invFun := fun c => ⟨a c,by rw [ha c]⟩
      left_inv := fun i => Subtype.ext i.property.symm
      right_inv := ha }
  have hA := Fintype.card_congr e
  have hJ := Fintype.card_subtype_compl (fun i => i = a (w i))
  have hle : Fintype.card C ≤ Fintype.card I :=
    Fintype.card_le_of_injective a (Function.LeftInverse.injective ha)
  dsimp [AllBlockFreeLabels]
  rw [hJ,hA]
  omega

end

theorem dense_affine_subcritical_failure {I C : Type*} [Fintype I] [Fintype C]
    [Nonempty C] (d : ℕ) (hcard : Fintype.card I ≤ (Fintype.card C - 1)*(d+1))
    (w : I → C) :
    Dense {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  by_cases hw : Function.Surjective w
  · choose a ha using hw
    have hcpos := Fintype.card_pos (α := C)
    have hJ := card_allBlockFreeLabels w a ha
    have hdim : Module.finrank ℝ ((Fin d → ℝ) × (AllBlockFreeLabels w a → ℝ)) <
        Module.finrank ℝ (C → Fin d → ℝ) := by
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card C - 1 + 1 = Fintype.card C := by omega
      nlinarith
    apply dense_iff_inter_open.mpr
    intro U hU hUne
    obtain ⟨x,hx⟩ := hUne
    let P : (C → Fin d → ℝ) → (I → Fin d → ℝ) := fun t i => x i + t (w i)
    have hP : Continuous P := continuous_pi (fun i => continuous_const.add (continuous_apply _))
    have hP0 : P 0 = x := by ext i k; simp [P]
    have hopen : IsOpen (P ⁻¹' U) := hU.preimage hP
    have hne : (P ⁻¹' U).Nonempty := ⟨0,by simpa only [Set.mem_preimage,hP0] using hx⟩
    have hdense := dense_compl_affineLinearMap_range
      (allBlockTranslationLinear d x w a) (fun c => x (a c)) hdim
    obtain ⟨t,htU,ht⟩ := hdense.inter_open_nonempty _ hopen hne
    exact ⟨P t,htU,fun hs => ht (allBlockTranslationLinear_of_success d x w a t hs)⟩
  · have heq : {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} =
        Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rintro ⟨u,hu,_⟩
      apply hw
      intro c
      by_contra hn
      have hz : ∀ i, (u c).val i = 0 := fun i => hu c i (fun hi => hn ⟨i,hi⟩)
      have hh := (u c).property.2
      exact zero_ne_one (by simpa only [hz, Finset.sum_const_zero] using hh)
    rw [heq]
    exact dense_univ

end AsymptoticSierksma
