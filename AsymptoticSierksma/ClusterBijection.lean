module
public import AsymptoticSierksma.ClusterModel
public import AsymptoticSierksma.PartitionCount

/-! A canonical form for the actual unordered partitions of the cluster model.
The first cluster labels the non-root blocks. Each remaining cluster is then
an independently chosen permutation of those labels. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The canonical coloring fixes the first cluster pointwise. -/
def clusterCanonicalColoring {d s : ℕ} (e : Fin d → Equiv.Perm (Fin s)) :
    Option (Fin (d+1) × Fin s) → Option (Fin s)
  | none => none
  | some (i,j) => some (Fin.cases j (fun k => e k j) i)

@[simp] theorem clusterCanonicalColoring_none {d s : ℕ}
    (e : Fin d → Equiv.Perm (Fin s)) : clusterCanonicalColoring e none = none := rfl

@[simp] theorem clusterCanonicalColoring_zero {d s : ℕ}
    (e : Fin d → Equiv.Perm (Fin s)) (j : Fin s) :
    clusterCanonicalColoring e (some (0,j)) = some j := rfl

@[simp] theorem clusterCanonicalColoring_succ {d s : ℕ}
    (e : Fin d → Equiv.Perm (Fin s)) (i : Fin d) (j : Fin s) :
    clusterCanonicalColoring e (some (i.succ,j)) = some (e i j) := rfl

theorem clusterCanonicalColoring_pattern {d s : ℕ}
    (e : Fin d → Equiv.Perm (Fin s)) : ClusterPattern (clusterCanonicalColoring e) := by
  intro i
  refine ⟨?_, ?_⟩
  · induction i using Fin.cases with
    | zero => intro j k h; simpa using h
    | succ i => intro j k h; exact (e i).injective (Option.some.inj h)
  · intro j
    simp [clusterCanonicalColoring]

/-- Every rooted pattern has one permutation in each cluster. -/
def clusterRowEquiv {d s : ℕ}
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s))
    (hroot : w none = none) (hw : ClusterPattern w) (i : Fin (d+1)) :
    Equiv.Perm (Fin s) := by
  let f : Fin s → Fin s := fun j => (w (some (i,j))).get
    (Option.ne_none_iff_isSome.mp (by simpa only [hroot] using (hw i).2 j))
  have hf (j : Fin s) : some (f j) = w (some (i,j)) := Option.some_get _
  have hinj : Function.Injective f := by
    intro j k h
    apply (hw i).1
    change w (some (i,j)) = w (some (i,k))
    rw [←hf j, ←hf k, h]
  exact Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩

@[simp] theorem clusterRowEquiv_some {d s : ℕ}
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s))
    (hroot : w none = none) (hw : ClusterPattern w) (i : Fin (d+1)) (j : Fin s) :
    some (clusterRowEquiv w hroot hw i j) = w (some (i,j)) := by
  exact Option.some_get _

/-- Matching every cluster to cluster zero removes all color names. -/
def clusterNormalize {d s : ℕ}
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s))
    (hroot : w none = none) (hw : ClusterPattern w) : Fin d → Equiv.Perm (Fin s) :=
  fun i => (clusterRowEquiv w hroot hw i.succ).trans
    (clusterRowEquiv w hroot hw 0).symm

theorem clusterNormalize_partition {d s : ℕ}
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s))
    (hroot : w none = none) (hw : ClusterPattern w) :
    coloringPartition (clusterCanonicalColoring (clusterNormalize w hroot hw)) =
      coloringPartition w := by
  let e := Equiv.optionCongr (clusterRowEquiv w hroot hw 0)
  have he (x) : e (clusterCanonicalColoring (clusterNormalize w hroot hw) x) = w x := by
    cases x with
    | none => exact hroot.symm
    | some x =>
      rcases x with ⟨i,j⟩
      induction i using Fin.cases with
      | zero => exact clusterRowEquiv_some w hroot hw 0 j
      | succ i =>
        change some ((clusterRowEquiv w hroot hw 0)
          ((clusterRowEquiv w hroot hw 0).symm
            (clusterRowEquiv w hroot hw i.succ j))) = _
        rw [Equiv.apply_symm_apply]
        exact clusterRowEquiv_some w hroot hw i.succ j
  apply Setoid.ext
  intro x y
  change _ = _ ↔ _ = _
  rw [←he x, ←he y]
  exact e.injective.eq_iff.symm

theorem clusterCanonicalColoring_partition_injective {d s : ℕ} :
    Function.Injective (fun e : Fin d → Equiv.Perm (Fin s) =>
      coloringPartition (clusterCanonicalColoring e)) := by
  intro e f h
  change coloringPartition (clusterCanonicalColoring e) =
    coloringPartition (clusterCanonicalColoring f) at h
  funext i
  apply Equiv.ext
  intro j
  have hrel : (coloringPartition (clusterCanonicalColoring e)).r
      (some (i.succ,j)) (some (0,e i j)) := by
    change clusterCanonicalColoring e _ = clusterCanonicalColoring e _
    simp
  rw [h] at hrel
  change clusterCanonicalColoring f _ = clusterCanonicalColoring f _ at hrel
  simpa using hrel.symm

/-- A canonical coloring gives a literal kernel equivalence relation in the
successful-partition finset. -/
def clusterCanonicalPartition (d s : ℕ) (e : Fin d → Equiv.Perm (Fin s)) :
    ↥(successfulColoringPartitions
      (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s)) ClusterPattern) := by
  classical
  refine ⟨coloringPartition (clusterCanonicalColoring e), ?_⟩
  simp only [successfulColoringPartitions, rootedSuccessfulColorings, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨clusterCanonicalColoring e, ⟨rfl, clusterCanonicalColoring_pattern e⟩, rfl⟩

/-- Canonical forms classify the unordered setoids, with no distinguished
names assigned to their non-root blocks. -/
def clusterPartitionEquiv (d s : ℕ) :
    ↥(successfulColoringPartitions
      (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s)) ClusterPattern) ≃
      (Fin d → Equiv.Perm (Fin s)) := by
  classical
  exact (Equiv.ofBijective (clusterCanonicalPartition d s) (by
    constructor
    · intro e f h
      exact clusterCanonicalColoring_partition_injective (congrArg Subtype.val h)
    · intro P
      have hmem := P.property
      simp only [successfulColoringPartitions, rootedSuccessfulColorings, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨w, ⟨hroot,hpattern⟩, hP⟩ := hmem
      refine ⟨clusterNormalize w hroot hpattern, ?_⟩
      apply Subtype.ext
      exact (clusterNormalize_partition w hroot hpattern).trans hP)).symm

/-- The inverse sends permutations to their explicit canonical kernel. -/
@[simp] theorem clusterPartitionEquiv_symm_apply (d s : ℕ)
    (e : Fin d → Equiv.Perm (Fin s)) :
    (clusterPartitionEquiv d s).symm e = clusterCanonicalPartition d s e := rfl

/-- Decoding and reconstructing leaves the actual equivalence relation unchanged. -/
theorem clusterPartitionEquiv_kernel_inverse (d s : ℕ)
    (P : ↥(successfulColoringPartitions
      (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s)) ClusterPattern)) :
    coloringPartition (clusterCanonicalColoring (clusterPartitionEquiv d s P)) = P.val := by
  exact congrArg Subtype.val ((clusterPartitionEquiv d s).symm_apply_apply P)

/-- Reconstructing and decoding leaves every cluster permutation unchanged. -/
@[simp] theorem clusterPartitionEquiv_canonical_inverse (d s : ℕ)
    (e : Fin d → Equiv.Perm (Fin s)) :
    clusterPartitionEquiv d s (clusterCanonicalPartition d s e) = e :=
  (clusterPartitionEquiv d s).apply_symm_apply e

/-- The exact unordered count, valid also for empty clusters and dimension zero. -/
theorem cluster_partitions_card (d s : ℕ) :
    (successfulColoringPartitions
      (none : Option (Fin (d+1) × Fin s)) (none : Option (Fin s)) ClusterPattern).card =
      (s.factorial)^d := by
  classical
  have h := Fintype.card_congr (clusterPartitionEquiv d s)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin] using h

end AsymptoticSierksma
