module
public import AsymptoticSierksma.AffineBoundedDimension
public import AsymptoticSierksma.AffineBoundedTranslation
public import AsymptoticSierksma.SelectionPersistence
public import Mathlib.Topology.Baire.Lemmas

/-! Dense configurations with no oversized successful block. The proof moves
the remaining blocks by independent translations and uses only a strict linear
dimension inequality. Coincident original points cause no exceptional case. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set

theorem dense_affine_failure_of_large_block {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq C]
    (d : ℕ) (w : I → C) (hw : Function.Surjective w) (b : C)
    (hcard : Fintype.card I = (Fintype.card C - 1)*(d+1)+1)
    (hbig : d+1 < Fintype.card {i // w i = b}) :
    Dense {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  letI : Nonempty C := ⟨b⟩
  choose a ha using hw
  have hD : Fintype.card {c : C // c ≠ b} = Fintype.card C - 1 := by
    simpa using Fintype.card_subtype_compl (fun c : C => c = b)
  have hJ := card_nonanchor_complement w a ha b
  rw [hD,hcard] at hJ
  have hdim : Module.finrank ℝ ((Fin d → ℝ) × (BlockFreeLabels w a b → ℝ)) <
      Module.finrank ℝ ({c : C // c ≠ b} → Fin d → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hD]
    change d + Fintype.card {i // w i ≠ b ∧ i ≠ a (w i)} < _
    nlinarith
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  let P : ({c : C // c ≠ b} → Fin d → ℝ) → (I → Fin d → ℝ) :=
    fun t i => x i + extendBlockTranslation b t (w i)
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    apply continuous_const.add
    dsimp [extendBlockTranslation]
    split_ifs <;> first | exact continuous_apply _ | exact continuous_const
  have hP0 : P 0 = x := by
    funext i
    simp only [P,extendBlockTranslation]
    split_ifs <;> simp
  have hopen : IsOpen (P ⁻¹' U) := hU.preimage hP
  have hne : (P ⁻¹' U).Nonempty := ⟨0,by simpa only [Set.mem_preimage,hP0] using hx⟩
  have hdense := dense_compl_affineLinearMap_range
    (blockTranslationLinear d x w a b) (fun c : {c : C // c ≠ b} => x (a c.val)) hdim
  obtain ⟨t,htU,ht⟩ := hdense.inter_open_nonempty _ hopen hne
  refine ⟨P t,htU,?_⟩
  intro hs
  exact ht (blockTranslationLinear_of_success d x w a ha b t hs)

theorem dense_affine_failure_of_unbounded (p d : ℕ) (hp : 1 < p)
    (w : Fin ((p-1)*(d+1)+1) → Fin p) (hw : ¬ ColoringBlocksBounded (d+1) w) :
    Dense {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      ¬ SuccessfulColoring _ (Fin p) (affineSimplexMap x) w} := by
  classical
  letI : NeZero p := ⟨by omega⟩
  by_cases hs : Function.Surjective w
  · simp only [ColoringBlocksBounded, not_forall, not_le] at hw
    obtain ⟨b,hb⟩ := hw
    apply dense_affine_failure_of_large_block d w hs b (by simp)
    rw [Fintype.card_subtype]
    convert hb using 1
    congr 1
    ext i
    simp
  · have heq : {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
        ¬ SuccessfulColoring _ (Fin p) (affineSimplexMap x) w} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun h => hs (SuccessfulColoring.surjective _ _ h)
    rw [heq]
    exact dense_univ

/-- At the critical number of labeled points there is a dense set of
configurations in which every successful partition has blocks of size at most
`d+1`. This precise property is sufficient for the bounded-block count. -/
theorem dense_affine_no_oversized_success (p d : ℕ) (hp : 1 < p) :
    Dense {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      ∀ w : Fin ((p-1)*(d+1)+1) → Fin p,
        SuccessfulColoring _ (Fin p) (affineSimplexMap x) w →
          ColoringBlocksBounded (d+1) w} := by
  classical
  let U (w : Fin ((p-1)*(d+1)+1) → Fin p) :=
    {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      SuccessfulColoring _ (Fin p) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w}
  have ho (w) : IsOpen (U w) := by
    by_cases hb : ColoringBlocksBounded (d+1) w
    · simp [U,hb]
    · simp only [U,hb,imp_false]
      exact (isClosed_affine_successfulColoring (E:=Fin d→ℝ) w).isOpen_compl
  have hd (w) : Dense (U w) := by
    by_cases hb : ColoringBlocksBounded (d+1) w
    · simpa [U,hb] using (dense_univ : Dense (Set.univ : Set (Fin ((p-1)*(d+1)+1)→Fin d→ℝ)))
    · simpa [U,hb] using dense_affine_failure_of_unbounded p d hp w hb
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨w,rfl⟩; exact ho w) (by rintro _ ⟨w,rfl⟩; exact hd w)
  simpa only [Set.sInter_range, U, Set.iInter_setOf] using h

end AsymptoticSierksma
