module
public import AsymptoticSierksma.BinarySierksma
public import AsymptoticSierksma.AffineBoundedDefinitions
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- With one part there is exactly one original-label partition, and it is
successful for every map. No geometric hypothesis is needed. -/
theorem tverbergPartitionCount_one (n : ℕ) {D : Type*}
    (f : RealSimplex (Fin (n+1))→D) : tverbergPartitionCount n 1 f=1 := by
  classical
  have hs : ∀w : Fin (n+1)→Fin 1,SuccessfulColoring _ (Fin 1) f w := by
    intro w
    refine ⟨fun _=>Classical.arbitrary (RealSimplex (Fin (n+1))),?_,?_⟩
    · intro c i h
      exact (h (Subsingleton.elim _ _)).elim
    · intro c d
      rfl
  have hr : ∀w : Fin (n+1)→Fin 1,w 0=0 := fun _=>Subsingleton.elim _ _
  simp [tverbergPartitionCount,successfulColoringPartitions,rootedSuccessfulColorings,hs,hr]

/-- The binary affine endpoint on the critical original simplex follows
from the certified continuous binary theorem. -/
theorem affine_two_parts_exists (d : ℕ) (x : Fin ((2-1)*(d+1)+1)→Fin d→ℝ) :
    1≤tverbergPartitionCount ((2-1)*(d+1)) 2 (affineSimplexMap x) := by
  generalize hn : (2-1)*(d+1)=N at x ⊢
  have he : N=d+1 := by omega
  clear hn
  subst N
  exact continuous_binary_sierksma d (affineSimplexMap x) (continuous_affineSimplexMap x)

/-- The two small values excluded by the odd-prime disk argument have a
positive actual unordered partition count without any conditional premise. -/
theorem affine_small_parts_exists (r d : ℕ) [NeZero r] (hr : r≤2)
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    1≤tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  have hpos := NeZero.pos r
  interval_cases r
  · simp [tverbergPartitionCount_one]
  · exact affine_two_parts_exists d x

end AsymptoticSierksma
