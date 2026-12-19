module
public import AsymptoticSierksma.FiniteTargetStars
public import AsymptoticSierksma.EquivariantChoice

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (B C : Type*)

/-- The actual finite boundary-join target complex. -/
def boundaryJoinComplex : PreAbstractSimplicialComplex (B × C) where
  faces := {s | s.Nonempty ∧ ∀ b, ∃ c, (b,c) ∉ s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨ht, ?_⟩
    intro b
    obtain ⟨c,hc⟩ := hs.2 b
    exact ⟨c,fun h => hc (hts h)⟩

variable (I D : Type*) [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
variable {V : Type*}
local instance : DecidableEq (Option D × C) := Classical.decEq _

/-- The open-star criterion for simpliciality: a common geometric point
forces all selected target vertices into one genuine target face. -/
theorem boundary_face_of_common_star (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty) (a : V → Option D × C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (h : ∀ v ∈ s, z ∈ zeroFreeVertexStar C I D f (a v)) :
    s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  refine ⟨Finset.image_nonempty.mpr hs, ?_⟩
  intro b
  obtain ⟨c,hc⟩ := (zeroFreeTargetMap C I D f z).property b
  refine ⟨c, ?_⟩
  intro hm
  obtain ⟨v,hv,ha⟩ := Finset.mem_image.mp hm
  have hp := h v hv
  change 0 < (zeroFreeTargetMap C I D f z).val.val (a v) at hp
  rw [ha,hc] at hp
  exact (lt_irrefl 0) hp

/-- A sufficiently fine finite family of vertex carriers admits a simplicial
star selector. The hypotheses state precisely the refinement data still needed. -/
theorem exists_finite_star_selector (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : PreAbstractSimplicialComplex V)
        (carrier : V → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z}),
        (∀ v, (carrier v).Nonempty) → (∀ v, Metric.diam (carrier v) ≤ ε) →
        (∀ s ∈ L, ∃ z, ∀ v ∈ s, z ∈ carrier v) →
        ∃ a : V → Option D × C,
          (∀ v, carrier v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
          ∀ s ∈ L, s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hmesh⟩ := exists_zeroFree_star_mesh C I D f hf
  refine ⟨ε,hε,?_⟩
  intro L carrier hne hdiam hcommon
  choose a ha using fun v => hmesh (carrier v) (hne v) (hdiam v)
  refine ⟨a,ha,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := hcommon s hs
  exact boundary_face_of_common_star C I D f s (L.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

/-- Equivariant star selection uses a free source action and transported
allowed target stars. It assumes no target freeness and performs no averaging. -/
theorem exists_equivariant_finite_star_selector
    {G : Type*} [Group G] [MulAction G V] [MulAction G (Option D × C)]
    (hfree : ∀ g : G, ∀ v : V, g • v = v → g = 1)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (L : PreAbstractSimplicialComplex V)
        (carrier : V → Set {z : DeletedJoin I C // InZeroFreeRealization I C f z}),
        (∀ v, (carrier v).Nonempty) → (∀ v, Metric.diam (carrier v) ≤ ε) →
        (∀ s ∈ L, ∃ z, ∀ v ∈ s, z ∈ carrier v) →
        (∀ (g : G) v w, carrier v ⊆ zeroFreeVertexStar C I D f w →
          carrier (g • v) ⊆ zeroFreeVertexStar C I D f (g • w)) →
        ∃ a : V → Option D × C,
          (∀ v, carrier v ⊆ zeroFreeVertexStar C I D f (a v)) ∧
          (∀ (g : G) (v : V), a (g • v) = g • a v) ∧
          ∀ s ∈ L, s.image a ∈ boundaryJoinComplex (Option D) C := by
  classical
  obtain ⟨ε,hε,hmesh⟩ := exists_zeroFree_star_mesh C I D f hf
  refine ⟨ε,hε,?_⟩
  intro L carrier hne hdiam hcommon htransport
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_choice hfree
    (fun v => {w | carrier v ⊆ zeroFreeVertexStar C I D f w})
    (fun v => hmesh (carrier v) (hne v) (hdiam v)) htransport
  refine ⟨a,ha,hequiv,?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := hcommon s hs
  exact boundary_face_of_common_star C I D f s (L.isRelLowerSet_faces hs).1 a z
    (fun v hv => ha v (hz v hv))

end AsymptoticSierksma
