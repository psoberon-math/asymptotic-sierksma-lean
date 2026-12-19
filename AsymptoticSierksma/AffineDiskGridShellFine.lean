module
public import AsymptoticSierksma.AffineDiskGridShell
public import AsymptoticSierksma.AffineDiskGridFine

/-! Uniform radial control for the actual even-offset outer shell. Clamping
does not require a nondegenerate inner simplex or a matching realization. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_grid_shell_radial_threshold_of_bounds {q : ℕ}
    (e : (Fin q → ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ L : ℕ, N ≤ L →
      ∀ t : Finset (Fin q → Fin (L+5)),
      (∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
        (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1) →
      (∃ v ∈ t, ¬ GridInnerVertex v) →
      ∀ y ∈ convexHull ℝ (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
        Set (Fin q → Fin (L+1)))), ∀ v ∈ t,
        dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint (gridEvenClamp v))) < ε := by
  classical
  have hecont := e.toLinearMap.continuous_of_finiteDimensional
  let S : Set (Fin q → ℝ) := Metric.sphere 0 1
  have hnonzero (z : Fin q → ℝ) (hz : z ∈ S) : e z ≠ 0 := by
    intro h
    have hz0 : z = 0 := e.injective (by simpa using h)
    simpa [S,hz0] using hz
  have hcont : ContinuousOn (embeddedGridDirection e) S := by
    exact (hecont.norm.continuousOn.inv₀
      (fun z hz => norm_ne_zero_iff.mpr (hnonzero z hz))).smul hecont.continuousOn
  have huc := (isCompact_sphere (0 : Fin q → ℝ) 1).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (2/δ))
  have hN0 : 0 < N := by
    have hh := (le_max_left (1:ℝ) (2/δ)).trans_lt hN
    exact_mod_cast (show (0:ℝ) < N by linarith)
  refine ⟨N,hN0,?_⟩
  intro L hNL t ht hout y hy v hv
  have hL : 0 < L := hN0.trans_le hNL
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  have hNL' : (N:ℝ) ≤ L := by exact_mod_cast hNL
  have hstep : (2:ℝ)/L < δ := by
    apply (div_lt_iff₀ hLp).mpr
    have hNδ := (div_lt_iff₀ hδ).mp ((le_max_right (1:ℝ) (2/δ)).trans_lt hN)
    nlinarith
  have hboundary := gridEvenClamp_shell_boundary_of_bounds t ht hout
  have hyS : y ∈ S := by
    simpa [S] using gridBoundary_hull_norm hL (t.image gridEvenClamp) hboundary y hy
  have hvh := subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
    (Finset.mem_image.mpr ⟨v,hv,rfl⟩ : gridEvenClamp v ∈ t.image gridEvenClamp))
  have hvS : gridPoint (gridEvenClamp v) ∈ S := by
    simpa [S] using gridBoundary_hull_norm hL (t.image gridEvenClamp) hboundary _ hvh
  apply hclose y hyS (gridPoint (gridEvenClamp v)) hvS
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr ((t.image gridEvenClamp).finite_toSet.image gridPoint).isBounded) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt ((gridEvenClamp_mesh_of_bounds hL t ht).trans_lt hstep)

theorem exists_grid_shell_radial_threshold {q : ℕ}
    (e : (Fin q → ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ L : ℕ, N ≤ L →
      ∀ t : Finset (Fin q → Fin (L+5)), t ∈ gridComplex (L+4) q →
      (∃ v ∈ t, ¬ GridInnerVertex v) →
      ∀ y ∈ convexHull ℝ (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
        Set (Fin q → Fin (L+1)))), ∀ v ∈ t,
        dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint (gridEvenClamp v))) < ε := by
  obtain ⟨N,hN,h⟩ := exists_grid_shell_radial_threshold_of_bounds e ε hε
  exact ⟨N,hN,fun L hL t ht => h L hL t (gridComplex_coordinate_bounds t ht)⟩

/-- Each actual clamped shell vertex supplies a unit vector in the fixed
space. This includes vertices in the two outer collar layers. -/
theorem embeddedGridShellDirection_unit {q L : ℕ} (e : (Fin q → ℝ) ≃ₗ[ℝ] E)
    (hL : 0 < L) (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) (v : Fin q → Fin (L+5)) (hv : v ∈ t) :
    ‖embeddedGridDirection e (gridPoint (gridEvenClamp v))‖ = 1 :=
  embeddedGridDirection_unit e hL (t.image gridEvenClamp)
    (gridEvenClamp_shell_boundary t ht hout) _
    (subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint
      (Finset.mem_image.mpr ⟨v,hv,rfl⟩ : gridEvenClamp v ∈ t.image gridEvenClamp)))

end AsymptoticSierksma
