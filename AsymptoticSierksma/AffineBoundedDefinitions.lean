module
public import AsymptoticSierksma.GeometricPartitionCount

/-! Affine configurations and the actual bounded-block partition count. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The affine map on the standard simplex prescribed by its labeled vertices. -/
def affineSimplexMap {I E : Type*} [Fintype I] [AddCommMonoid E] [Module ℝ E]
    (x : I → E) (u : RealSimplex I) : E :=
  ∑ i, u.val i • x i

@[fun_prop]
theorem continuous_affineSimplexMap {I E : Type*} [Fintype I]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x : I → E) :
    Continuous (affineSimplexMap x) := by
  exact continuous_finset_sum _ fun i _ =>
    (continuous_simplex_coordinate I i).smul continuous_const

/-- Every color class uses at most `s` of the original labels. -/
def ColoringBlocksBounded {I C : Type*} [Fintype I]
    (s : ℕ) (w : I → C) : Prop := by
  classical
  exact ∀ c, (Finset.univ.filter (fun i => w i = c)).card ≤ s

/-- The actual successful unordered partitions with bounded nonempty blocks. -/
def boundedTverbergPartitionCount (n r s : ℕ) [NeZero r]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin (n+1) → E) : ℕ :=
  (successfulColoringPartitions (0 : Fin (n+1)) (0 : Fin r)
    (fun w => SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) w ∧
      ColoringBlocksBounded s w)).card

theorem ColoringBlocksBounded.relabel {I C : Type*} [Fintype I]
    {s : ℕ} {w : I → C} (hw : ColoringBlocksBounded s w) (e : Equiv.Perm C) :
    ColoringBlocksBounded s (fun i => e (w i)) := by
  classical
  intro c
  simpa only [Equiv.apply_eq_iff_eq_symm_apply] using hw (e.symm c)

theorem ColoringBlocksBounded.partition_invariant {I C : Type*}
    [Fintype I] [Fintype C] {s : ℕ} {w v : I → C}
    (hw : Function.Surjective w) (hpart : coloringPartition w = coloringPartition v)
    (hb : ColoringBlocksBounded s w) : ColoringBlocksBounded s v := by
  obtain ⟨e, he⟩ := exists_relabel_of_partition_eq w v hw
    (surjective_of_partition_eq w v hw hpart) hpart
  simpa only [show (fun i => e (w i)) = v from funext he] using hb.relabel e

end AsymptoticSierksma
