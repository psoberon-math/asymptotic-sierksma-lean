module
public import AsymptoticSierksma.ClusterGeometry
public import AsymptoticSierksma.ClusterConverse
public import AsymptoticSierksma.ClusterBijection
public import AsymptoticSierksma.ClusterPartitionTransport

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- A coloring succeeds exactly when each corner sends its copies bijectively
to the blocks other than the barycenter's block. -/
theorem cluster_success_iff_pattern (d s : ℕ)
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s)) :
    SuccessfulColoring _ _ (affineSimplexMap (clusterPoints d s)) w ↔ ClusterPattern w :=
  ⟨clusterPattern_of_success d s w, success_of_clusterPattern w⟩

theorem clusterSuccessfulPartitions_eq (d s : ℕ) :
    successfulColoringPartitions (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterPoints d s))) =
    successfulColoringPartitions none none ClusterPattern :=
  congrArg (successfulColoringPartitions none none)
    (funext fun w => propext (cluster_success_iff_pattern d s w))

/-- The equivalence uses the copy at corner zero to name each ordinary block.
Its domain consists of the actual successful unordered partitions. -/
def clusterSuccessfulPartitionEquiv (d s : ℕ) :
    ↥(successfulColoringPartitions (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterPoints d s)))) ≃
      (Fin d → Equiv.Perm (Fin s)) :=
  (Equiv.subtypeEquivRight (fun P => by
    rw [clusterSuccessfulPartitions_eq d s])).trans (clusterPartitionEquiv d s)

/-- Successful unordered partitions on the original numbered labels,
identified by the copies at corner zero. -/
def clusteredPartitionEquiv (d s : ℕ) :
    ↥(successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterConfiguration d (s+1))))) ≃
      (Fin d → Equiv.Perm (Fin s)) :=
  (clusterFinPartitionTransportEquiv d s).trans (clusterSuccessfulPartitionEquiv d s)

/-- To read the permutation, find the copy at corner zero in the same block. -/
theorem clusteredPartitionEquiv_read (d s : ℕ)
    (P : ↥(successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterConfiguration d (s+1))))))
    (i : Fin d) (j k : Fin s) :
    (clusteredPartitionEquiv d s P) i j = k ↔
      P.val.r (clusterLabelEquiv d s (some (i.succ,j))) (clusterLabelEquiv d s (some (0,k))) := by
  let Q := clusterFinPartitionTransportEquiv d s P
  let T : ↥(successfulColoringPartitions (none : Option (Fin (d+1) × Fin s))
      (none : Option (Fin s)) ClusterPattern) := ⟨Q.val, clusterSuccessfulPartitions_eq d s ▸ Q.property⟩
  change (clusterPartitionEquiv d s T) i j = k ↔ T.val.r (some (i.succ,j)) (some (0,k))
  rw [←clusterPartitionEquiv_kernel_inverse d s T]
  change _ ↔ some _ = some _
  simp

/-- Exact count for every positive number of parts, including the single-block
case and configurations in zero-dimensional space. -/
theorem clustered_exact_count (d r : ℕ) [NeZero r] :
    tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap (clusterConfiguration d r)) =
      ((r-1).factorial)^d := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ s =>
    change (successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterConfiguration d (s+1))))).card = s.factorial^d
    have h := Fintype.card_congr (clusteredPartitionEquiv d s)
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      using h

/-- Reading off the block of each copy gives a bijection on the literal
unordered partitions of the numbered labels. The permutation value is the
unique copy of corner zero in the same block. -/
theorem exists_clusteredPartitionEquiv (d s : ℕ) :
    ∃ e : ↥(successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring _ _ (affineSimplexMap (clusterConfiguration d (s+1))))) ≃
        (Fin d → Equiv.Perm (Fin s)),
      ∀ P i j k, e P i j = k ↔ P.val.r
        (clusterLabelEquiv d s (some (i.succ,j))) (clusterLabelEquiv d s (some (0,k))) :=
  ⟨clusteredPartitionEquiv d s, clusteredPartitionEquiv_read d s⟩

end AsymptoticSierksma
