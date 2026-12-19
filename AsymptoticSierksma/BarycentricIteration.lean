module
public import AsymptoticSierksma.BarycentricMesh
public import AsymptoticSierksma.BarycentricRefinement
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual iterated barycentric mesh refinement

The vertices at each stage are the nonempty faces of the previous stage;
faces are inclusion chains, and the new point map takes their barycenters.
Every original dimension bound is preserved, while the mesh contracts by
`N/(N+1)` on each iteration and becomes smaller than every positive radius.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
universe u v
variable {A : Type u} [Fintype A] {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual point map on subdivision vertices. -/
def subdivisionPoint (K : PreAbstractSimplicialComplex A) (v : A → E)
    (s : BarycentricVertex K) : E := faceAverage s.val v

omit [Fintype A] in
/-- Every actual subdivision face satisfies the mesh contraction estimate. -/
theorem barycentric_subdivision_mesh (K : PreAbstractSimplicialComplex A) (v : A → E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K, s.card≤N+1)
    (hmesh : ∀ s ∈ K, Metric.diam (v '' (s : Set A))≤D)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    Metric.diam (subdivisionPoint K v '' (t : Set (BarycentricVertex K))) ≤
      (N:ℝ)/(N+1)*D := by
  classical
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨s,hs,rfl⟩ _ ⟨u,hu,rfl⟩
  by_cases he : s=u
  · subst u
    simp only [dist_self]
    positivity
  · rcases ht.2 hs hu he with hsu | hus
    · exact (faceAverage_nested_diam_dimension s.val u.val
        ((K.isRelLowerSet_faces s.property).1) hsu v N (hcard u.val u.property)).trans
        (mul_le_mul_of_nonneg_left (hmesh u.val u.property) (by positivity))
    · rw [dist_comm]
      exact (faceAverage_nested_diam_dimension u.val s.val
        ((K.isRelLowerSet_faces u.property).1) hus v N (hcard s.val s.property)).trans
        (mul_le_mul_of_nonneg_left (hmesh s.val s.property) (by positivity))

/-- The same dimension bound survives actual subdivision. -/
theorem barycentric_subdivision_card (K : PreAbstractSimplicialComplex A) (N : ℕ)
    (hcard : ∀ s ∈ K, s.card≤N+1)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) : t.card≤N+1 := by
  obtain ⟨s,hs,hmax⟩ := barycentric_chain_has_max K t ht
  exact (barycentric_chain_card_le K t ht s hmax).trans (hcard s.val s.property)

/-- A finite abstract complex together with its actual vertex positions. -/
structure FiniteGeometricComplex (E : Type v) where
  Vertex : Type u
  finiteVertex : Fintype Vertex
  complex : PreAbstractSimplicialComplex Vertex
  point : Vertex → E

attribute [instance] FiniteGeometricComplex.finiteVertex

namespace FiniteGeometricComplex

/-- One genuine chains-of-faces subdivision with centroid positions. -/
def subdivide (K : FiniteGeometricComplex E) : FiniteGeometricComplex E where
  Vertex := BarycentricVertex K.complex
  finiteVertex := Fintype.ofFinite _
  complex := (barycentricSubdivision K.complex).toPreAbstractSimplicialComplex
  point := subdivisionPoint K.complex K.point

/-- Repeated actual barycentric subdivision, including the initial complex. -/
def iterate (K : FiniteGeometricComplex E) : ℕ → FiniteGeometricComplex E
  | 0 => K
  | n+1 => (iterate K n).subdivide

/-- The full geometric-power mesh estimate for actual iterated subdivision. -/
theorem iterate_card_mesh (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D) :
    ∀ r, (∀ s ∈ (K.iterate r).complex, s.card≤N+1) ∧
      (∀ s ∈ (K.iterate r).complex,
        Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))≤
          ((N:ℝ)/(N+1))^r*D) := by
  intro r
  induction r with
  | zero =>
    dsimp only [iterate]
    constructor
    · exact hcard
    · intro s hs
      convert hmesh s hs using 1
      · rfl
      · simp
  | succ r ih =>
    dsimp only [iterate,subdivide]
    constructor
    · intro s hs
      exact barycentric_subdivision_card (K.iterate r).complex N ih.1 s hs
    · intro s hs
      have h := barycentric_subdivision_mesh (K.iterate r).complex (K.iterate r).point N
        (((N:ℝ)/(N+1))^r*D) (by positivity) ih.1 ih.2 s hs
      convert h using 1
      · rfl
      · rw [pow_succ]; ring

/-- Arbitrarily fine meshes occur after finitely many actual subdivisions. -/
theorem exists_iterate_mesh_lt (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r, ∀ s ∈ (K.iterate r).complex,
      Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))<ε := by
  have hq0 : 0≤(N:ℝ)/(N+1) := by positivity
  have hq1 : (N:ℝ)/(N+1)<1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hlim : Filter.Tendsto (fun r : ℕ => ((N:ℝ)/(N+1))^r*D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  have hev : ∀ᶠ r : ℕ in Filter.atTop, ((N:ℝ)/(N+1))^r*D<ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨r,hr⟩ := hev.exists
  exact ⟨r,fun s hs => ((K.iterate_card_mesh N D hD hcard hmesh r).2 s hs).trans_lt hr⟩

end FiniteGeometricComplex
end AsymptoticSierksma
