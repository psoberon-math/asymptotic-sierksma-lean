module
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Setoid.Partition
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
section Geometry
variable (I C : Type*) [Fintype I] [Fintype C]

/-- The ordinary real simplex on the original vertex labels. -/
abbrev RealSimplex := stdSimplex ℝ I

/-- The prescribed original-label faces have a common image point. -/
def SuccessfulColoring {D : Type*} (f : RealSimplex I → D) (w : I → C) : Prop :=
  ∃ x : C → RealSimplex I,
    (∀ c i, w i ≠ c → (x c).val i = 0) ∧ ∀ c d, f (x c) = f (x d)
end Geometry

/-- The unordered partition into color fibers. -/
def coloringPartition {I C : Type*} (c : I → C) : Setoid I := Setoid.ker c

/-- Rooting selects color zero for one fixed original vertex. -/
def rootedSuccessfulColorings {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun c => c i₀ = c₀ ∧ Success c)

/-- Forget color names, retain every original vertex label. -/
def successfulColoringPartitions {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (Setoid I) := by
  classical
  exact (rootedSuccessfulColorings i₀ c₀ Success).image coloringPartition

/-- Number of actual unordered Tverberg partitions of the original labels. -/
def tverbergPartitionCount (n r : ℕ) [NeZero r] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) : ℕ :=
  (successfulColoringPartitions (0 : Fin (n+1)) (0 : Fin r)
    (SuccessfulColoring (Fin (n+1)) (Fin r) f)).card

/-- The affine map on the standard simplex prescribed by its labeled vertices. -/
def affineSimplexMap {I E : Type*} [Fintype I] [AddCommMonoid E] [Module ℝ E]
    (x : I → E) (u : RealSimplex I) : E :=
  ∑ i, u.val i • x i

/-- The least actual unordered count over all critical indexed affine configurations. -/
def affineMinimumPartitionCount (d r : ℕ) [NeZero r] : ℕ :=
  sInf (Set.range (fun x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ =>
    tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)))

/-- The least actual unordered count over all continuous maps on the critical simplex. -/
def continuousMinimumPartitionCount (d r : ℕ) [NeZero r] : ℕ :=
  sInf (Set.range (fun f : {f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ // Continuous f} =>
    tverbergPartitionCount ((r-1)*(d+1)) r f.val))

/-- The affine minimum is attained by a genuine indexed configuration. -/
theorem affineMinimumPartitionCount_attained (d r : ℕ) [NeZero r] :
    ∃x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ,
      tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)=
        affineMinimumPartitionCount d r := by
  sorry

/-- The continuous minimum is attained by a genuine continuous map. -/
theorem continuousMinimumPartitionCount_attained (d r : ℕ) [NeZero r] :
    ∃f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ,Continuous f ∧
      tverbergPartitionCount ((r-1)*(d+1)) r f=continuousMinimumPartitionCount d r := by
  sorry

/-- The genuine continuous worst-case count at every prime power has an
explicit exponential lower loss and the exact factorial upper benchmark. -/
theorem sharp_continuous_primePower_sandwich (p k d : ℕ) [Fact p.Prime] (hk : 0<k) :
    (p^k-1).factorial^d≤16^((p^k-1)*(d+1))*continuousMinimumPartitionCount d (p^k) ∧
    continuousMinimumPartitionCount d (p^k)≤(p^k-1).factorial^d := by
  sorry


/-- One integer base works in every positive dimension and for every
number of parts at least two, including configurations with repeated images. -/
theorem uniform_affine_sierksma :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ d r : ℕ, [NeZero r] → 1 ≤ d → 2 ≤ r →
      ∀ x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ,
        (r-1).factorial^d ≤ A^((r-1)*(d+1)) *
          tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  sorry

/-- The attained minimum has the same uniform loss and the exact clustered
upper bound. -/
theorem uniform_affine_sandwich :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ d r : ℕ, [NeZero r] → 1 ≤ d → 2 ≤ r →
      (r-1).factorial^d ≤ A^((r-1)*(d+1)) * affineMinimumPartitionCount d r ∧
      affineMinimumPartitionCount d r ≤ (r-1).factorial^d := by
  sorry

end AsymptoticSierksma
