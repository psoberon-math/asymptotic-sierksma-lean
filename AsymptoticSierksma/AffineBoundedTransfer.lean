module
public import AsymptoticSierksma.SelectionPersistence
public import AsymptoticSierksma.AllPrimeSierksma
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set Filter Topology

theorem affine_bounded_prime_of_dense (p d : ℕ) [Fact p.Prime]
    (hdense : Dense {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      ∀ w : Fin ((p-1)*(d+1)+1) → Fin p,
        SuccessfulColoring _ _ (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w})
    (x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ) :
    p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1)) * Nat.factorial (p-1) *
      boundedTverbergPartitionCount ((p-1)*(d+1)) p (d+1) x := by
  classical
  let n := (p-1)*(d+1)
  have hnb := eventually_affine_successfulColorings_subset (C := Fin p) x
  obtain ⟨y,hy,hgen⟩ := (mem_closure_iff_nhds.mp (hdense x) _ hnb)
  have hc := continuous_prime_sierksma_all p d (affineSimplexMap y) (continuous_affineSimplexMap y)
  refine hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  unfold successfulColoringPartitions
  apply Finset.image_mono
  intro w hw
  simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
  exact ⟨hw.1,hy w hw.2,hgen w hw.2⟩
end AsymptoticSierksma
