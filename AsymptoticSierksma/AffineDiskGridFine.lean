module
public import AsymptoticSierksma.AffineDiskGridGeometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual unit direction in the fixed subspace associated to a cube point. -/
def embeddedGridDirection {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (y : Fin q→ℝ) : E :=
  NormedSpace.normalize (e y)

/-- Every sufficiently fine grid, not just one chosen grid, gives the required
uniform boundary estimate in the inherited norm of the actual fixed space. -/
theorem exists_grid_boundary_radial_threshold {q : ℕ}
    (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0<ε) :
    ∃N:ℕ,0<N ∧ ∀L:ℕ,N≤L → ∀t∈gridBoundaryComplex L q,
      ∀y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→Fin (L+1)))),∀v∈t,
      dist (embeddedGridDirection e y) (embeddedGridDirection e (gridPoint v))<ε := by
  have hecont := e.toLinearMap.continuous_of_finiteDimensional
  let S : Set (Fin q→ℝ) := Metric.sphere 0 1
  have hnonzero (z : Fin q→ℝ) (hz : z∈S) : e z≠0 := by
    intro h
    have hz0 : z=0 := e.injective (by simpa using h)
    simpa [S,hz0] using hz
  have hcont : ContinuousOn (embeddedGridDirection e) S := by
    exact (hecont.norm.continuousOn.inv₀
      (fun z hz=>norm_ne_zero_iff.mpr (hnonzero z hz))).smul hecont.continuousOn
  have huc := (isCompact_sphere (0 : Fin q→ℝ) 1).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (2/δ))
  have hN0 : 0<N := by
    have hh := (le_max_left (1:ℝ) (2/δ)).trans_lt hN
    exact_mod_cast (show (0:ℝ)<N by linarith)
  refine ⟨N,hN0,?_⟩
  intro L hNL t ht y hy v hv
  have hL : 0<L := hN0.trans_le hNL
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hNL' : (N:ℝ)≤L := by exact_mod_cast hNL
  have hstep : (2:ℝ)/L<δ := by
    apply (div_lt_iff₀ hLp).mpr
    have hNδ := (div_lt_iff₀ hδ).mp ((le_max_right (1:ℝ) (2/δ)).trans_lt hN)
    nlinarith
  have hyS : y∈S := by
    simpa [S] using gridBoundary_hull_norm hL t ht.2 y hy
  have hvh := subset_convexHull ℝ _ (Set.mem_image_of_mem gridPoint hv)
  have hvS : gridPoint v∈S := by
    simpa [S] using gridBoundary_hull_norm hL t ht.2 (gridPoint v) hvh
  apply hclose y hyS (gridPoint v) hvS
  have hdist := Metric.dist_le_diam_of_mem
    (isBounded_convexHull.mpr (t.finite_toSet.image gridPoint).isBounded) hy hvh
  rw [convexHull_diam] at hdist
  exact hdist.trans_lt ((gridComplex_mesh hL t ht.1).trans_lt hstep)

/-- The radial directions really are unit vectors, with no unproved
normalization or nonzero premise at boundary points. -/
theorem embeddedGridDirection_unit {q L : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E)
    (hL : 0<L) (t : Finset (Fin q→Fin (L+1))) (ht : GridBoundaryFace t)
    (y : Fin q→ℝ) (hy : y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→Fin (L+1))))) :
    ‖embeddedGridDirection e y‖=1 := by
  apply NormedSpace.norm_normalize
  intro hz
  have hy0 : y=0 := e.injective (by simpa using hz)
  have hnorm := gridBoundary_hull_norm hL t ht y hy
  simp [hy0] at hnorm

/-- The manuscript's actual Euclidean fixed subspace admits an arbitrarily
fine parity grid with the required uniform boundary direction estimate. -/
theorem exists_affineDisk_grid_radial_threshold (p r d : ℕ) [NeZero p]
    (ε : ℝ) (hε : 0<ε) :
    ∃N:ℕ,0<N ∧ ∀L:ℕ,N≤L → ∀t∈gridBoundaryComplex L ((r-p)*(d+1)),
      ∀y∈convexHull ℝ (gridPoint '' (t : Set (Fin ((r-p)*(d+1))→Fin (L+1)))),∀v∈t,
      dist (embeddedGridDirection (affineDiskFixedCoordinates p r d) y)
        (embeddedGridDirection (affineDiskFixedCoordinates p r d) (gridPoint v))<ε :=
  exists_grid_boundary_radial_threshold (affineDiskFixedCoordinates p r d) ε hε

end AsymptoticSierksma
