module
public import AsymptoticSierksma.AffineAsymptotic
public import AsymptoticSierksma.StaircaseEstimate
public import Mathlib.Order.Lattice.Nat

/-! Genuine worst-case counts, minimized over all indexed affine
configurations and all continuous maps on the critical simplex. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The least actual unordered partition count among all affine
configurations of the critical number of original labels. -/
def affineMinimumPartitionCount (d r : ℕ) [NeZero r] : ℕ :=
  sInf (Set.range (fun x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ =>
    tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)))

/-- The least actual unordered partition count among all continuous maps
from the critical real simplex to the original coordinate space. -/
def continuousMinimumPartitionCount (d r : ℕ) [NeZero r] : ℕ :=
  sInf (Set.range (fun f : {f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ // Continuous f} =>
    tverbergPartitionCount ((r-1)*(d+1)) r f.val))

/-- The affine minimum is attained, as a nonempty set of natural counts
has a least member; no compactness or genericity premise is needed. -/
theorem affineMinimumPartitionCount_attained (d r : ℕ) [NeZero r] :
    ∃x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ,
      tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x)=
        affineMinimumPartitionCount d r := by
  exact Nat.sInf_mem (s:=Set.range
    (fun x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ =>
      tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x))) ⟨_,⟨0,rfl⟩⟩

/-- The continuous minimum is also attained by a genuine continuous map. -/
theorem continuousMinimumPartitionCount_attained (d r : ℕ) [NeZero r] :
    ∃f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ,Continuous f ∧
      tverbergPartitionCount ((r-1)*(d+1)) r f=continuousMinimumPartitionCount d r := by
  obtain ⟨f,hf⟩ := Nat.sInf_mem (s:=Set.range
    (fun f : {f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ // Continuous f} =>
      tverbergPartitionCount ((r-1)*(d+1)) r f.val))
    ⟨_,⟨⟨fun _=>0,continuous_const⟩,rfl⟩⟩
  exact ⟨f.val,f.property,hf⟩

theorem affineMinimumPartitionCount_le (d r : ℕ) [NeZero r]
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    affineMinimumPartitionCount d r≤tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) :=
  Nat.sInf_le ⟨x,rfl⟩

theorem continuousMinimumPartitionCount_le (d r : ℕ) [NeZero r]
    (f : RealSimplex (Fin ((r-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    continuousMinimumPartitionCount d r≤tverbergPartitionCount ((r-1)*(d+1)) r f :=
  Nat.sInf_le ⟨⟨f,hf⟩,rfl⟩

/-- Every affine configuration supplies a continuous map, hence the
continuous worst-case count is at most the affine worst-case count. -/
theorem continuousMinimumPartitionCount_le_affine (d r : ℕ) [NeZero r] :
    continuousMinimumPartitionCount d r≤affineMinimumPartitionCount d r := by
  obtain ⟨x,hx⟩ := affineMinimumPartitionCount_attained d r
  rw [←hx]
  exact continuousMinimumPartitionCount_le d r _ (continuous_affineSimplexMap x)

/-- The complete affine asymptotic lower bound applies to the attained
minimum, uniformly over every positive number of parts. -/
theorem affineMinimumPartitionCount_factorial_lower (d : ℕ) :
    ∃C : ℝ,0≤C ∧ ∀r : ℕ,[NeZero r] →
      ((r-1).factorial:ℝ)^d≤Real.exp (C*(r:ℝ))*(affineMinimumPartitionCount d r:ℝ) := by
  obtain ⟨C,hC,h⟩ := affine_all_r_sierksma_asymptotic d
  refine ⟨C,hC,?_⟩
  intro r _
  obtain ⟨x,hx⟩ := affineMinimumPartitionCount_attained d r
  simpa only [hx] using h r x

/-- The explicit prime-power lower bound for the genuine continuous minimum. -/
theorem continuousMinimumPartitionCount_primePower_lower (p k d : ℕ) [Fact p.Prime]
    (hk : 0<k) :
    (p^k-1).factorial^d≤16^((p^k-1)*(d+1))*continuousMinimumPartitionCount d (p^k) := by
  obtain ⟨f,hf,he⟩ := continuousMinimumPartitionCount_attained d (p^k)
  simpa only [he] using continuous_primePower_sierksma_factorial p k d hk f hf

end AsymptoticSierksma
