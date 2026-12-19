module
public import AsymptoticSierksma.EquivariantSimplexStarCovers
public import AsymptoticSierksma.CoverSubcomplexSelectors

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Fintype D]
  [AddCommGroup C] [Nonempty I] [Nontrivial C]

/-- The actual discrete star carrier at a genuine equivariant refinement stage. -/
def zeroFreeStageCarrier (f : RealSimplex I → D → ℝ) (r : ℕ) :=
  discreteVertexStar ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
    (zeroFreeEquivariantVertex I C D f r)

/-- The invariant chart subcomplex on the unchanged refined vertex type. -/
def zeroFreeChartComplex {J T : Type*} (f : RealSimplex I → D → ℝ)
    (U : J → T → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (r : ℕ) (j : J) :=
  coverSubcomplex ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex
    (zeroFreeStageCarrier I C D f r) U j

/-- A combined finite target-star cover yields actual invariant chart
subcomplexes covering every refined simplex, with equivariant simplicial maps
into the specified finite targets. No chart is assumed nonempty. -/
theorem exists_zeroFree_chart_simplicial_cover {J T : Type*}
    [Nonempty T] [DecidableEq T]
    (f : RealSimplex I → D → ℝ)
    (actions : J → MulAction (Multiplicative C) T)
    (U : J → T → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hopen : ∀ j t, IsOpen (U j t))
    (hcover : (⋃jt : J × T,U jt.1 jt.2)=Set.univ)
    (hUtransport : ∀ j (g : Multiplicative C) t z,z∈U j t →
      g • z∈U j ((actions j).smul g t))
    (N : J → PreAbstractSimplicialComplex T)
    (hnerve : ∀ j (s : Finset T),s.Nonempty → ∀ z,
      (∀ t∈s,z∈U j t) → s∈N j) :
    ∃ r, ∃ a : J → ((zeroFreeEquivariantComplex I C D f).iterate r).geometry.Vertex → T,
      (∀ s∈((zeroFreeEquivariantComplex I C D f).iterate r).geometry.complex,
        ∃ j,s∈zeroFreeChartComplex I C D f U r j) ∧
      (∀ j (g : Multiplicative C) s,s∈zeroFreeChartComplex I C D f U r j →
        s.image (g • ·)∈zeroFreeChartComplex I C D f U r j) ∧
      (∀ j (g : Multiplicative C) v,a j (g • v)=(actions j).smul g (a j v)) ∧
      ∀ j s,s∈zeroFreeChartComplex I C D f U r j → s.image (a j)∈N j := by
  classical
  obtain ⟨r,hr⟩ := exists_zeroFree_equivariant_refinement_simplexStars I C D f
    (fun jt : J × T => U jt.1 jt.2) (fun jt => hopen jt.1 jt.2) hcover
  let K := (zeroFreeEquivariantComplex I C D f).iterate r
  let x := zeroFreeEquivariantVertex I C D f r
  let carrier := zeroFreeStageCarrier I C D f r
  have htransport : ∀ j (g : Multiplicative C) v t,carrier v⊆U j t →
      carrier (g • v)⊆U j ((actions j).smul g t) := by
    intro j g v t hv z hz
    have hz' := discreteVertexStar_smul K.geometry.complex x K.face_stable
      (zeroFreeEquivariantVertex_smul I C D f r) g⁻¹ (g • v) z hz
    rw [inv_smul_smul] at hz'
    have h := hUtransport j g t (g⁻¹ • z) (hv hz')
    simpa only [smul_inv_smul] using h
  have hK : ∀ (g : Multiplicative C) s,s∈K.geometry.complex →
      s.image (g • ·)∈K.geometry.complex := by
    intro g s hs
    convert K.face_stable g s hs using 1
  obtain ⟨a,ha,heq,hsimp⟩ := exists_equivariant_chart_simplicial_maps actions carrier U
    htransport (zeroFreeEquivariant_vertex_free I C D f r) K.geometry.complex N
    (discreteVertexStars_common K.geometry.complex x) hnerve
  refine ⟨r,a,?_,?_,heq,hsimp⟩
  · apply coverSubcomplex_covers K.geometry.complex carrier U
    intro s hs
    obtain ⟨⟨j,t⟩,h⟩ := hr s hs
    exact ⟨j,t,h⟩
  · exact coverSubcomplex_stable_actions actions carrier U htransport K.geometry.complex hK

end AsymptoticSierksma
