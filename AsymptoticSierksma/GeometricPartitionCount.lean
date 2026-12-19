module

public import AsymptoticSierksma.PartitionCount
public import AsymptoticSierksma.GeometricTestMap

/-! Exact factorial count for geometric Tverberg partitions of the original labeled simplex. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

variable (I C : Type*) [Fintype I] [Fintype C] [Nonempty I]

/-- The common-image condition depends only on the unordered partition of
original labels, including configurations with unused barycentric coordinates. -/
theorem SuccessfulColoring.partition_invariant {D : Type*} {f : RealSimplex I → D}
    (c d : I → C) (hpart : coloringPartition c = coloringPartition d)
    (hc : SuccessfulColoring I C f c) : SuccessfulColoring I C f d := by
  have hcs := SuccessfulColoring.surjective I C hc
  have hds := surjective_of_partition_eq c d hcs hpart
  obtain ⟨e, he⟩ := exists_relabel_of_partition_eq c d hcs hds hpart
  have hd := SuccessfulColoring.relabel I C hc e
  simpa only [show (fun i => e (c i)) = d from funext he] using hd

/-- Every unordered successful partition has exactly `(card C-1)!` rooted
full colorings. Both sides refer to the actual common-image condition for f. -/
theorem geometric_rootedColorings_card {D : Type*} (f : RealSimplex I → D)
    (i₀ : I) (c₀ : C) :
    (rootedSuccessfulColorings i₀ c₀ (SuccessfulColoring I C f)).card =
      Nat.factorial (Fintype.card C - 1) *
        (successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f)).card := by
  apply rootedSuccessfulColorings_card
  · intro c hc
    exact SuccessfulColoring.surjective I C hc
  · exact fun c d hpart hc => SuccessfulColoring.partition_invariant I C c d hpart hc

/-- Concrete original vertex labels and exactly r nonempty unordered blocks.
No topology or general-position assumption is needed for this counting identity. -/
theorem labeled_geometric_rootedColorings_card (N r : ℕ) [NeZero r]
    {D : Type*} (f : RealSimplex (Fin (N+1)) → D) :
    (rootedSuccessfulColorings (0 : Fin (N+1)) (0 : Fin r)
      (SuccessfulColoring (Fin (N+1)) (Fin r) f)).card =
      Nat.factorial (r-1) *
        (successfulColoringPartitions (0 : Fin (N+1)) (0 : Fin r)
          (SuccessfulColoring (Fin (N+1)) (Fin r) f)).card := by
  simpa only [Fintype.card_fin] using
    geometric_rootedColorings_card (Fin (N+1)) (Fin r) f 0 0

end AsymptoticSierksma
