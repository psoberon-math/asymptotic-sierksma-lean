module
public import AsymptoticSierksma.AffineDiskAction
public import AsymptoticSierksma.ZeroFreeComplex
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The genuine proper skeleton: at least one original position is unused. -/
def affineProperSkeleton (I C : Type*) [Fintype I] [Fintype C] : Set (DeletedJoin I C) :=
  {z | ∃i,∀c,z.val.val (i,c)=0}

theorem isClosed_affineProperSkeleton (I C : Type*) [Fintype I] [Fintype C] :
    IsClosed (affineProperSkeleton I C) := by
  simp only [affineProperSkeleton,Set.ofPred_exists,Set.ofPred_forall]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iInter
  intro c
  exact isClosed_eq ((continuous_simplex_coordinate (I × C) (i,c)).comp continuous_subtype_val)
    continuous_const

theorem isCompact_affineProperSkeleton (I C : Type*)
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C] :
    IsCompact (affineProperSkeleton I C) := (isClosed_affineProperSkeleton I C).isCompact

@[fun_prop] theorem continuous_affineSarkariaEuclideanMap {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) :
    Continuous (affineSarkariaEuclideanMap (C:=C) x) := by
  unfold affineSarkariaEuclideanMap
  apply continuous_finsetSum
  intro ic _
  exact ((continuous_simplex_coordinate (I × C) ic).comp continuous_subtype_val).smul continuous_const

/-- A concrete finite bound, independent of every color shift and disk simplex. -/
def affineSarkariaVertexBound {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) : ℝ := 1 + ∑ic : I × C,‖affineSarkariaEuclideanVertex x ic.1 ic.2‖

theorem affineSarkariaVertexBound_pos {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) :
    0<affineSarkariaVertexBound (C:=C) x := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem affineSarkariaVertex_le_bound {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (x : I → D → ℝ) (i : I) (c : C) :
    ‖affineSarkariaEuclideanVertex x i c‖≤affineSarkariaVertexBound (C:=C) x := by
  have h := Finset.single_le_sum (fun ic (_:ic∈(Finset.univ : Finset (I × C)))=>
    norm_nonneg (affineSarkariaEuclideanVertex x ic.1 ic.2)) (Finset.mem_univ (i,c))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- Compactness supplies a strictly positive minimum on the actual proper
skeleton whenever the original affine test map has no zero there. -/
theorem exists_affineSarkaria_skeleton_minimum {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0) :
    ∃δ : ℝ,0<δ ∧ ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖ := by
  by_cases hne : (affineProperSkeleton I C).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (isCompact_affineProperSkeleton I C).exists_isMinOn hne
      (continuous_affineSarkariaEuclideanMap x).norm.continuousOn
    refine ⟨‖affineSarkariaEuclideanMap x z‖,?_,hmin⟩
    apply norm_pos_iff.mpr
    intro h
    apply hzero z hz
    rw [←affineSarkariaMap_eq_geometricTestMap]
    exact (affineSarkariaEuclideanMap_eq_zero_iff x z).mp h
  · exact ⟨1,zero_lt_one,fun z hz=>(hne ⟨z,hz⟩).elim⟩

/-- Actual geometric constants for the boundary mesh argument. No lower
norm bound or vertex bound is left as an independent premise. -/
theorem exists_affineDisk_mesh_constants {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0) :
    ∃δ ε : ℝ,0<δ ∧ 0<ε ∧ affineSarkariaVertexBound (C:=C) x*ε<δ ∧
      (∀(i : I) (c : C),‖affineSarkariaEuclideanVertex x i c‖≤affineSarkariaVertexBound (C:=C) x) ∧
      ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖ := by
  obtain ⟨δ,hδ,hmin⟩ := exists_affineSarkaria_skeleton_minimum x hzero
  let M := affineSarkariaVertexBound (C:=C) x
  have hM : 0<M := affineSarkariaVertexBound_pos x
  refine ⟨δ,δ/(2*M),hδ,by positivity,?_,affineSarkariaVertex_le_bound x,hmin⟩
  change M*(δ/(2*M))<δ
  have he : M*(δ/(2*M))=δ/2 := by field_simp
  rw [he]
  linarith

end AsymptoticSierksma
