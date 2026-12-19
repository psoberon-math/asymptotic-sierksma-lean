module
public import AsymptoticSierksma.PrimeSourceAction
public import AsymptoticSierksma.EquivariantRefinement

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
section Transport
variable {G V X : Type*} [Group G] [DecidableEq V] [MulAction G V]
  [PseudoMetricSpace X] [MulAction G X]

/-- Discrete stars commute with a genuine simplicial group action. -/
theorem discreteVertexStar_smul (K : PreAbstractSimplicialComplex V) (x : V → X)
    (hK : ∀ (g : G) s, s ∈ K → g • s ∈ K)
    (hx : ∀ (g : G) v, x (g • v) = g • x v)
    (g : G) (v : V) (z : X) (hz : z ∈ discreteVertexStar K x v) :
    g • z ∈ discreteVertexStar K x (g • v) := by
  obtain ⟨s,hs,hv,u,hu,rfl⟩ := hz
  exact ⟨g • s,hK g s hs,Finset.smul_mem_smul_finset hv,
    g • u,Finset.smul_mem_smul_finset hu,(hx g u).symm⟩
end Transport

variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]
local instance : DecidableEq (I × C) := Classical.decEq _
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- Original simplex vertex coordinates commute with regular color translation. -/
theorem zeroFreeGeometric_point_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (v : I × C) :
    (zeroFreeGeometricComplex I C D f).point (g • v) =
      g • (zeroFreeGeometricComplex I C D f).point v := by
  funext w
  simp only [zeroFreeGeometricComplex, originalZeroFreeVertex, originalJoinVertex,
    simplexOnDeletedJoinFace, colorCoordinate_smul, Pi.single_apply]
  have he : w = g • v ↔ (w.1,-g.toAdd+w.2) = v := by
    rcases v with ⟨i,c⟩
    rcases w with ⟨j,d⟩
    simp only [colorVertex_smul,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,by simpa [add_assoc] using congrArg (fun a => g.toAdd+a) h⟩
  simp only [he]
  split_ifs <;> rfl

/-- The actual original zero-free geometric complex, equipped with regular
color translation. -/
def zeroFreeEquivariantComplex (f : RealSimplex I → D → ℝ) :
    EquivariantGeometricComplex (Multiplicative C) ((I × C) → ℝ) where
  geometry := zeroFreeGeometricComplex I C D f
  decidableVertex := Classical.decEq _
  vertexAction := colorVertexAction I C
  face_stable := by
    intro g s hs
    convert zeroFreeComplex_smul I C D f g hs using 1 <;> rfl
  point_smul := by
    intro g v
    convert zeroFreeGeometric_point_smul I C D f g v using 1 <;> rfl

/-- The underlying actual centroid iteration still lies in original zero-free faces. -/
theorem zeroFreeEquivariant_isRefinement (f : RealSimplex I → D → ℝ) (r : ℕ) :
    IsZeroFreeRefinement I C D f ((zeroFreeEquivariantComplex I C D f).iterate r).geometry := by
  rw [EquivariantGeometricComplex.iterate_geometry]
  exact isZeroFreeRefinement_iterate I C D f r

/-- Actual zero-free points at vertices of the equivariant centroid refinement. -/
def zeroFreeEquivariantVertex (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  refinementVertex I C D f ((zeroFreeEquivariantComplex I C D f).iterate r).geometry
    (zeroFreeEquivariant_isRefinement I C D f r)

theorem zeroFreeEquivariantVertex_coordinates (f : RealSimplex I → D → ℝ) (r : ℕ)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex) :
    (zeroFreeEquivariantVertex I C D f r v).val.val.val =
      ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.point v :=
  refinementVertex_coordinates I C D f _ _ v

theorem zeroFreeEquivariantVertex_smul (f : RealSimplex I → D → ℝ) (r : ℕ)
    (g : Multiplicative C)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex) :
    zeroFreeEquivariantVertex I C D f r (g • v) = g • zeroFreeEquivariantVertex I C D f r v := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  rw [zeroFree_smul_coordinates,zeroFreeEquivariantVertex_coordinates,
    zeroFreeEquivariantVertex_coordinates,EquivariantGeometricComplex.iterate_point_smul]

/-- The actual action on every refined vertex set is free. -/
theorem zeroFreeEquivariant_vertex_free (f : RealSimplex I → D → ℝ) (r : ℕ)
    (g : Multiplicative C)
    (v : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex)
    (h : g • v = v) : g = 1 := by
  apply zeroFree_translation_free I C D f g (zeroFreeEquivariantVertex I C D f r v)
  rw [←zeroFreeEquivariantVertex_smul,h]

/-- The original deleted-join face action is already free. -/
theorem zeroFreeEquivariant_face_free (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (s : Finset (I × C)) (hs : s ∈ zeroFreeComplex I C f)
    (he : g • s = s) : g = 1 := by
  obtain ⟨⟨i,c⟩,hc⟩ := hs.1.1
  have hg : (i,g.toAdd+c) ∈ s := by
    rw [←he]
    exact Finset.smul_mem_smul_finset hc
  have hcolor := hs.1.2 i (g.toAdd+c) c hg hc
  apply Multiplicative.toAdd.injective
  exact add_right_cancel (by simpa using hcolor : g.toAdd+c = 0+c)

/-- A continuous map gives an actual finite equivariant simplicial approximation
on some genuine centroid subdivision of its original zero-free complex. -/
theorem exists_zeroFree_equivariant_simplicial_approximation
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ r, ∃ a : ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex → Option D × C,
      (∀ v, discreteVertexStar ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
        (zeroFreeEquivariantVertex I C D f r) v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
      (∀ (g : Multiplicative C) v, a (g • v) = g • a v) ∧
      ∀ s ∈ ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
        s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hsmall⟩ := exists_zeroFree_star_mesh C I D f hf
  obtain ⟨r,hr⟩ := exists_zeroFree_refinement_mesh_lt I C D f (ε/2) (by positivity)
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  have hKr : K.geometry = (zeroFreeGeometricComplex I C D f).iterate r :=
    EquivariantGeometricComplex.iterate_geometry _ r
  have hmesh0 : ∀ s ∈ K.geometry.complex,
      Metric.diam (K.geometry.point '' (s : Set K.geometry.Vertex)) < ε/2 := by
    rw [hKr]
    exact hr
  have hx : ∀ v, (x v).val.val.val = K.geometry.point v :=
    zeroFreeEquivariantVertex_coordinates I C D f r
  have hmesh : ∀ s ∈ K.geometry.complex,
      Metric.diam (x '' (s : Set K.geometry.Vertex)) ≤ ε/2 := by
    intro s hs
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change dist (x v).val.val.val (x w).val.val.val ≤ ε/2
    rw [hx,hx]
    exact (Metric.dist_le_diam_of_mem ((s.finite_toSet.image K.geometry.point).isBounded)
      ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩).trans (hmesh0 s hs).le
  have hsingle : ∀ v : K.geometry.Vertex, {v} ∈ K.geometry.complex := by
    rw [hKr]
    exact zeroFreeRefinement_singleton I C D f r
  have hne : ∀ v, (discreteVertexStar K.geometry.complex x v).Nonempty :=
    discreteVertexStar_nonempty _ _ hsingle
  have hd : ∀ v, Metric.diam (discreteVertexStar K.geometry.complex x v) ≤ ε := by
    intro v
    convert discreteVertexStar_diam_le K.geometry.complex x (ε/2) (by positivity) hmesh v using 1
    ring
  have htransport : ∀ (g : Multiplicative C) v w,
      discreteVertexStar K.geometry.complex x v ⊆ zeroFreeVertexStar C I D f w →
      discreteVertexStar K.geometry.complex x (g • v) ⊆ zeroFreeVertexStar C I D f (g • w) := by
    intro g v w h z hz
    have hz' := discreteVertexStar_smul K.geometry.complex x K.face_stable
      (zeroFreeEquivariantVertex_smul I C D f r) g⁻¹ (g • v) z hz
    rw [inv_smul_smul] at hz'
    have ht := zeroFreeVertexStar_smul I C D f g w (g⁻¹ • z) (h hz')
    simpa only [smul_inv_smul] using ht
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I C D f r)
    (fun v => {w | discreteVertexStar K.geometry.complex x v ⊆ zeroFreeVertexStar C I D f w})
    (fun v => hsmall _ (hne v) (hd v)) htransport
  refine ⟨r,a,ha,hequiv,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := discreteVertexStars_common K.geometry.complex x s hs
  exact boundary_face_of_common_star C I D f s (K.geometry.complex.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end AsymptoticSierksma
