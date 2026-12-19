module
public import AsymptoticSierksma.AffineBoundedSubcritical
public import AsymptoticSierksma.TestMapZeros

/-! Density of actual affine configurations whose deleted-join test map is
nonzero on the entire proper skeleton. The result holds for every number of
colors, independently of primality. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set

theorem dense_affine_subcritical_no_success {I C : Type*} [Fintype I] [Fintype C]
    [Nonempty C] (d : ℕ) (hcard : Fintype.card I ≤ (Fintype.card C - 1)*(d+1)) :
    Dense {x : I → Fin d → ℝ | ∀ w : I → C,
      ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  let U (w : I → C) := {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w}
  have ho (w) : IsOpen (U w) := (isClosed_affine_successfulColoring w).isOpen_compl
  have hd (w) : Dense (U w) := dense_affine_subcritical_failure d hcard w
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨w,rfl⟩; exact ho w) (by rintro _ ⟨w,rfl⟩; exact hd w)
  simpa only [Set.sInter_range,U,Set.iInter_ofPred] using h

/-- Removing a zero barycentric coordinate gives an actual simplex point. -/
def simplexOmitIndex {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I)
    (u : RealSimplex I) (hu : u.val i₀ = 0) : RealSimplex {i : I // i ≠ i₀} :=
  ⟨fun i => u.val i.val, fun i => u.property.1 i.val, by
    have hsum := Finset.sum_subtype (p := fun i : I => i ≠ i₀) (F:=inferInstance)
      (Finset.univ.filter (fun i => i ≠ i₀)) (by simp) u.val
    rw [← hsum]
    calc
      _ = ∑ i : I, u.val i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have h : i = i₀ := by simpa using hi
        simpa [h] using hu
      _ = 1 := u.property.2⟩

theorem affineSimplexMap_simplexOmitIndex {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid E] [Module ℝ E] (x : I → E) (i₀ : I) (u : RealSimplex I)
    (hu : u.val i₀ = 0) :
    affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val) (simplexOmitIndex i₀ u hu) =
      affineSimplexMap x u := by
  classical
  change (∑ i : {i : I // i ≠ i₀}, u.val i.val • x i.val) = ∑ i, u.val i • x i
  have hsum := Finset.sum_subtype (p := fun i : I => i ≠ i₀) (F:=inferInstance)
    (Finset.univ.filter (fun i => i ≠ i₀)) (by simp) (fun i => u.val i • x i)
  refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  intro i _ hi
  have h : i = i₀ := by simpa using hi
  simp [h,hu]

theorem exists_coloringFacet {I C : Type*} [Fintype I] [Fintype C] [Nonempty C]
    (z : DeletedJoin I C) : ∃ w : I → C, InColoringFacet I C w z := by
  classical
  let w : I → C := fun i => if h : ∃ c, z.val.val (i,c) ≠ 0 then
    Classical.choose h else Classical.choice inferInstance
  refine ⟨w,?_⟩
  intro i c hi
  by_contra hz
  have he : ∃ c, z.val.val (i,c) ≠ 0 := ⟨c,hz⟩
  have hw : z.val.val (i,w i) ≠ 0 := by
    simpa only [w,dif_pos he] using Classical.choose_spec he
  exact (mul_ne_zero hw hz) (z.property i (w i) c hi)

theorem no_punctured_success_geometricTestMap_ne_zero {I C : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C] [DecidableEq I]
    (d : ℕ) (x : I → Fin d → ℝ)
    (hx : ∀ (i₀ : I) (w : {i : I // i ≠ i₀} → C),
      ¬ SuccessfulColoring _ C
        (affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val)) w)
    (z : DeletedJoin I C) (hz : ∃ i, ∀ c, z.val.val (i,c) = 0) :
    geometricTestMap I C (Fin d) (affineSimplexMap x) z ≠ 0 := by
  intro hzero
  obtain ⟨i₀,hi₀⟩ := hz
  obtain ⟨w,hw⟩ := exists_coloringFacet z
  obtain ⟨hm,hf⟩ := (geometricTestMap_zero_iff I C (Fin d) (affineSimplexMap x) z).mp hzero
  have hmne (c) : colorMass I C z c ≠ 0 := by
    rw [hm c]
    exact one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α:=C))
  have hu (c) : (colorPoint I C z c).val i₀ = 0 := by
    have he := colorMass_mul_colorPoint I C z c i₀
    rw [hi₀ c] at he
    exact (mul_eq_zero.mp he).resolve_left (hmne c)
  apply hx i₀ (fun i => w i.val)
  refine ⟨fun c => simplexOmitIndex i₀ (colorPoint I C z c) (hu c),?_,?_⟩
  · intro c i hi
    change (colorPoint I C z c).val i.val = 0
    have he := colorMass_mul_colorPoint I C z c i.val
    rw [hw i.val c hi] at he
    exact (mul_eq_zero.mp he).resolve_left (hmne c)
  · intro c e
    rw [affineSimplexMap_simplexOmitIndex,affineSimplexMap_simplexOmitIndex]
    exact hf c e

/-- Generic configurations have no zero on any face missing an original label. -/
theorem dense_affine_properSkeleton_zeroFree (r d : ℕ) (hr : 1 < r) :
    Dense {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      ∀ z : DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃ i, ∀ c, z.val.val (i,c) = 0) →
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z ≠ 0} := by
  classical
  letI : NeZero r := ⟨by omega⟩
  let I := Fin ((r-1)*(d+1)+1)
  let U (i₀ : I) := {x : I → Fin d → ℝ | ∀ w : {i : I // i ≠ i₀} → Fin r,
    ¬ SuccessfulColoring _ (Fin r)
      (affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val)) w}
  have ho (i₀ : I) : IsOpen (U i₀) := by
    have hc : Continuous (fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) :=
      continuous_pi (fun i => continuous_apply i.val)
    change IsOpen ((fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) ⁻¹'
      {y | ∀ w, ¬ SuccessfulColoring _ (Fin r) (affineSimplexMap y) w})
    apply IsOpen.preimage hc
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun w => (isClosed_affine_successfulColoring w).isOpen_compl)
  have hd (i₀ : I) : Dense (U i₀) := by
    have hcard : Fintype.card {i : I // i ≠ i₀} ≤ (Fintype.card (Fin r)-1)*(d+1) := by
      simp [I,Fintype.card_subtype_compl]
    have h := dense_affine_subcritical_no_success (C:=Fin r) d hcard
    have hopen : IsOpenMap
        (fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) :=
      isOpenMap_snd.comp (Homeomorph.piSplitAt i₀ (fun _ : I => Fin d → ℝ)).isOpenMap
    exact h.preimage hopen
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨i,rfl⟩; exact ho i) (by rintro _ ⟨i,rfl⟩; exact hd i)
  apply h.mono
  intro x hx z hz
  apply no_punctured_success_geometricTestMap_ne_zero d x ?_ z hz
  intro i w
  exact (Set.mem_sInter.mp hx (U i) ⟨i,rfl⟩) w

/-- Excluding finitely many oversized successful colorings is an open condition. -/
theorem isOpen_affine_no_oversized_success (r d : ℕ) :
    IsOpen {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      ∀ w : Fin ((r-1)*(d+1)+1) → Fin r,
        SuccessfulColoring _ (Fin r) (affineSimplexMap x) w →
          ColoringBlocksBounded (d+1) w} := by
  classical
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  by_cases hb : ColoringBlocksBounded (d+1) w
  · simp [hb]
  · simp only [hb,imp_false]
    exact (isClosed_affine_successfulColoring (E:=Fin d→ℝ) w).isOpen_compl

/-- Both affine genericity properties can be imposed simultaneously and
arbitrarily close to any prescribed configuration. -/
theorem dense_affine_bounded_and_properSkeleton (r d : ℕ) (hr : 1 < r) :
    Dense {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      (∀ w : Fin ((r-1)*(d+1)+1) → Fin r,
        SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w) ∧
      ∀ z : DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃ i, ∀ c, z.val.val (i,c) = 0) →
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z ≠ 0} :=
  (dense_affine_no_oversized_success r d hr).inter_of_isOpen_left
    (dense_affine_properSkeleton_zeroFree r d hr) (isOpen_affine_no_oversized_success r d)

end AsymptoticSierksma
