module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The image of a closed face under the barycentric affine map is precisely
the hull of its indexed vertex images. Equal images may have different labels. -/
theorem affine_face_hull_iff {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (x : I → E) (s : Set I) (z : E) :
    z ∈ convexHull ℝ (x '' s) ↔
      ∃ u : RealSimplex I, (∀ i, i ∉ s → u.val i = 0) ∧ affineSimplexMap x u = z := by
  classical
  constructor
  · intro h
    obtain ⟨J, inst, v, y, hv, hv1, hy, hz⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose g hg hgy using hy
    let u := fun i : I => ∑ j, if g j = i then v j else 0
    have hu1 : ∑ i, u i = 1 := by simp [u, Finset.sum_comm, hv1]
    refine ⟨⟨u, fun i => Finset.sum_nonneg (fun j _ => by split <;> simp [hv]), hu1⟩, ?_, ?_⟩
    · intro i hi
      apply Finset.sum_eq_zero
      intro j _
      simp [show g j ≠ i from fun eq => hi (eq ▸ hg j)]
    · change ∑ i, (∑ j, if g j = i then v j else 0) • x i = z
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      simpa [ite_smul,hgy] using hz
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨a,ha⟩ : s.Nonempty := by
      by_contra! hs
      have hz : ∀ i, u.val i = 0 := fun i => hu i (by simpa [hs])
      have := u.property.2
      simp [hz] at this
    let y := fun i => if i ∈ s then x i else x a
    apply mem_convexHull_of_exists_fintype (R := ℝ) u.val y u.property.1 u.property.2
    · intro i
      dsimp [y]
      split <;> exact Set.mem_image_of_mem _ (by assumption)
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [y,h,hu i]

theorem successful_affine_iff_common_hulls {I C E : Type*} [Fintype I] [Fintype C]
    [Nonempty C] [AddCommGroup E] [Module ℝ E] (x : I → E) (w : I → C) :
    SuccessfulColoring I C (affineSimplexMap x) w ↔
      ∃ z, ∀ c, z ∈ convexHull ℝ (x '' {i | w i = c}) := by
  classical
  constructor
  · rintro ⟨u,hs,he⟩
    refine ⟨affineSimplexMap x (u (Classical.arbitrary C)), fun c => ?_⟩
    exact (affine_face_hull_iff _ _ _).2 ⟨u c, hs c, he _ _⟩
  · rintro ⟨z,h⟩
    choose u hs he using fun c => (affine_face_hull_iff _ _ _).1 (h c)
    exact ⟨u,hs,fun c c' => (he c).trans (he c').symm⟩
end AsymptoticSierksma
