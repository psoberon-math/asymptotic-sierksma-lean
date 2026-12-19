module
public import AsymptoticSierksma.BoundaryNormalization
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open scoped BigOperators
variable (B C : Type*) [Fintype B] [Fintype C]

/-- The usual open vertex star in the barycentric realization of the target. -/
def boundaryVertexStar (bc : B × C) : Set (BoundaryJoinRealization B C) :=
  {z | 0 < z.val.val bc}

theorem isOpen_boundaryVertexStar (bc : B × C) : IsOpen (boundaryVertexStar B C bc) :=
  isOpen_lt continuous_const
    ((continuous_simplex_coordinate (B × C) bc).comp continuous_subtype_val)

/-- Every target point is in at least one open vertex star. -/
theorem boundaryVertexStars_cover :
    (⋃ bc : B × C, boundaryVertexStar B C bc) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hp : ∃ bc : B × C, 0 < z.val.val bc := by
    by_contra h
    push_neg at h
    have hs : (∑ bc : B × C, z.val.val bc) ≤ 0 := Finset.sum_nonpos (fun bc _ => h bc)
    rw [z.val.property.2] at hs
    norm_num at hs
  obtain ⟨bc,hbc⟩ := hp
  exact Set.mem_iUnion.mpr ⟨bc,hbc⟩

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I] [Nonempty C]

/-- Pullback of a target vertex star along the genuine normalized test map. -/
def zeroFreeVertexStar (f : RealSimplex I → D → ℝ) (v : Option D × C) :
    Set {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  (zeroFreeTargetMap C I D f) ⁻¹' boundaryVertexStar (Option D) C v

theorem isOpen_zeroFreeVertexStar (f : RealSimplex I → D → ℝ) (hf : Continuous f)
    (v : Option D × C) : IsOpen (zeroFreeVertexStar C I D f v) :=
  (isOpen_boundaryVertexStar (Option D) C v).preimage (continuous_zeroFreeTargetMap C I D f hf)

theorem zeroFreeVertexStars_cover (f : RealSimplex I → D → ℝ) :
    (⋃ v : Option D × C, zeroFreeVertexStar C I D f v) = Set.univ := by
  simp only [zeroFreeVertexStar, ← Set.preimage_iUnion, boundaryVertexStars_cover,
    Set.preimage_univ]

/-- A positive uniform radius for the actual open-star cover. This is the
compactness step used by simplicial approximation, proved for every continuous f. -/
theorem exists_zeroFree_star_radius (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : {z : DeletedJoin I C // InZeroFreeRealization I C f z},
        ∃ v : Option D × C, Metric.ball z δ ⊆ zeroFreeVertexStar C I D f v := by
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric
    (s := Set.univ) isCompact_univ (isOpen_zeroFreeVertexStar C I D f hf)
    (by rw [zeroFreeVertexStars_cover])
  exact ⟨δ,hδ,fun z => hcover z (Set.mem_univ z)⟩

/-- Every sufficiently small nonempty geometric set fits in one pulled-back
vertex star; in particular this applies to stars in a sufficiently fine refinement. -/
theorem exists_zeroFree_star_mesh (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ S : Set {z : DeletedJoin I C // InZeroFreeRealization I C f z},
        S.Nonempty → Metric.diam S ≤ ε →
        ∃ v : Option D × C, S ⊆ zeroFreeVertexStar C I D f v :=
  CompactSpace.lebesgue_number_lemma (zeroFreeVertexStar C I D f)
    (isOpen_zeroFreeVertexStar C I D f hf) (zeroFreeVertexStars_cover C I D f)

end AsymptoticSierksma
