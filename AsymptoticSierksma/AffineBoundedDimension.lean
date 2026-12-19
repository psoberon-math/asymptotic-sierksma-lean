module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The linear dimension obstruction used to remove oversized affine blocks. -/

@[expose] public section
noncomputable section
open Set
namespace AsymptoticSierksma

/-- A lower-dimensional linear image misses a dense set of translations. -/
theorem dense_compl_linearMap_range {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (L : V →ₗ[ℝ] W) (hdim : Module.finrank ℝ V < Module.finrank ℝ W) :
    Dense ((LinearMap.range L : Set W)ᶜ) := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have htop := (LinearMap.range L).eq_top_of_nonempty_interior'
    (Set.nonempty_iff_ne_empty.mpr h)
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := by
    rw [← finrank_top ℝ W, ← htop]
    exact L.finrank_range_le
  omega

/-- The complement of every affine translate of a lower-dimensional image is dense. -/
theorem dense_compl_affineLinearMap_range {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (L : V →ₗ[ℝ] W) (b : W)
    (hdim : Module.finrank ℝ V < Module.finrank ℝ W) :
    Dense {y : W | y + b ∉ LinearMap.range L} := by
  exact (dense_compl_linearMap_range L hdim).preimage (isOpenMap_add_right b)

end AsymptoticSierksma
