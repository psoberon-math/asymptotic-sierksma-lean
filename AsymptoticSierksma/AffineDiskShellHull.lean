module
public import AsymptoticSierksma.AffineDiskShell
public import Mathlib.Analysis.Convex.Join

/-! Nonvanishing on whole closed shell simplices, including the cases in
which all barycentric mass lies on just one side of the shell. -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace AsymptoticSierksma

theorem affineDisk_convex_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) (b : ℝ) :
    Convex ℝ {z : E | ⟪z,y⟫_ℝ ≤ b} := by
  intro u hu v hv a c ha hc hac
  change ⟪a • u+c • v,y⟫_ℝ ≤ b
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left hu ha
  have h2 := mul_le_mul_of_nonneg_left hv hc
  calc
    _ ≤ a*b+c*b := add_le_add h1 h2
    _ = (a+c)*b := by ring
    _ = b := by rw [hac,one_mul]

/-- The full convex hull of actual inner and outer vertex images avoids zero.
The inner norm condition is supplied by the proper-skeleton minimum. -/
theorem affineDisk_shell_convexHull_zero_notMem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S T : Set E) (y : E) (δ M ε : ℝ) (hδ : 0 < δ) (hε : ε < 1)
    (hmesh : M*ε < δ*(1-ε))
    (hinner : ∀ A ∈ convexHull ℝ S, δ ≤ ‖A‖)
    (hscore : ∀ A ∈ S, ⟪A,y⟫_ℝ ≤ M*ε)
    (houter : ∀ B ∈ T, ‖B‖ ≤ 1)
    (houterScore : ∀ B ∈ T, ⟪B,y⟫_ℝ ≤ -(1-ε)) :
    (0:E) ∉ convexHull ℝ (S ∪ T) := by
  have hscoreHull : ∀ A ∈ convexHull ℝ S, ⟪A,y⟫_ℝ ≤ M*ε :=
    convexHull_min hscore (affineDisk_convex_inner_le y (M*ε))
  have houterScoreHull : ∀ B ∈ convexHull ℝ T, ⟪B,y⟫_ℝ ≤ -(1-ε) :=
    convexHull_min houterScore (affineDisk_convex_inner_le y (-(1-ε)))
  have houterHull : ∀ B ∈ convexHull ℝ T, ‖B‖ ≤ 1 := by
    intro B hB
    have hsub : T ⊆ Metric.closedBall (0:E) 1 := by
      intro z hz
      simpa using houter z hz
    have h := convexHull_min hsub (convex_closedBall (0:E) 1) hB
    simpa using h
  intro hz
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · rw [convexHull_union hs ht] at hz
      obtain ⟨A,hA,B,hB,hab⟩ := mem_convexJoin.mp hz
      obtain ⟨a,b,ha,hb,hsum,heq⟩ := hab
      have hb' : b = 1-a := by linarith
      have hbound : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,by linarith⟩
      have hneg : 1-ε ≤ ⟪-B,y⟫_ℝ := by
        rw [inner_neg_left]
        have hh := houterScoreHull B hB
        linarith
      have h := affineDisk_shell_mix_ne_zero A (-B) y δ M ε a hδ hε hmesh
        (hinner A hA) (by simpa only [norm_neg] using houterHull B hB)
        (hscoreHull A hA) hneg hbound
      apply h
      simpa only [neg_neg,hb'] using heq
    · have ht' : T = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
      rw [ht',Set.union_empty] at hz
      have h := hinner 0 hz
      simpa only [norm_zero,not_le.mpr hδ] using h
  · have hs' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [hs',Set.empty_union] at hz
    have h := houterScoreHull 0 hz
    simp only [inner_zero_left] at h
    linarith

end AsymptoticSierksma
