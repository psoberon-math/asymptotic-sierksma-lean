module
public import AsymptoticSierksma.PartitionRelabel
public import AsymptoticSierksma.PrimePowerDegrees
public import AsymptoticSierksma.ProductCountingStatements
public import AsymptoticSierksma.UnfinishedTargets
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- `ZMod p` and `Fin p` give the exact same unordered partitions. -/
theorem zmod_geometric_partitions_fin (p N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→D) :
    successfulColoringPartitions (0:Fin (N+1)) (0:ZMod p)
      (SuccessfulColoring (Fin (N+1)) (ZMod p) f) =
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin p)
      (SuccessfulColoring (Fin (N+1)) (Fin p) f) :=
  geometric_partitions_fin f 0 0 p (ZMod.card p)

theorem zmod_partition_count_eq (p N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→D) :
    (successfulColoringPartitions (0:Fin (N+1)) (0:ZMod p)
      (SuccessfulColoring (Fin (N+1)) (ZMod p) f)).card = tverbergPartitionCount N p f := by
  rw [zmod_geometric_partitions_fin]
  rfl

/-- The product color group and the conventional `Fin (p^m)` have the exact
same successful partition set on the unchanged original vertex labels. -/
theorem primePower_geometric_partitions_fin (p m N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→D) :
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin m→ZMod p)
      (SuccessfulColoring (Fin (N+1)) (Fin m→ZMod p) f) =
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin (p^m))
      (SuccessfulColoring (Fin (N+1)) (Fin (p^m)) f) :=
  geometric_partitions_fin f 0 0 (p^m) (by simp)

theorem primePower_partition_count_eq (p m N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→D) :
    (successfulColoringPartitions (0:Fin (N+1)) (0:Fin m→ZMod p)
      (SuccessfulColoring (Fin (N+1)) (Fin m→ZMod p) f)).card =
        tverbergPartitionCount N (p^m) f := by
  rw [primePower_geometric_partitions_fin]
  rfl

/-- Transport only the displayed dimension equality of a simplex map. -/
def simplexDimensionCast {n N : ℕ} {D : Type*} (h : n=N)
    (f : RealSimplex (Fin (N+1))→D) : RealSimplex (Fin (n+1))→D :=
  fun x=>f (cast (congrArg (fun b=>↥(RealSimplex (Fin (b+1)))) h) x)

/-- An equality of displayed dimensions changes neither the map nor the
original-label partition count after its canonical dependent transport. -/
theorem tverbergPartitionCount_dimensionCast {n N : ℕ} (r : ℕ) [NeZero r]
    {D : Type*} (h : n=N) (f : RealSimplex (Fin (N+1))→D) :
    tverbergPartitionCount n r (simplexDimensionCast h f) = tverbergPartitionCount N r f := by
  subst N
  rfl

/-- The odd-prime product bound at exactly the manuscript degrees and
original dimension, with the genuine supported-cochain bridge still explicit. -/
theorem odd_primePower_count_specialized (p m d : ℕ) [Fact p.Prime] (hp : 2<p)
    {D : Type*} (f : RealSimplex (Fin ((p^m-1)*(d+1)+1))→D)
    (A : OrderedJoinCochain (ZMod p) (Fin m→ZMod p)
      (∑ i,2*manuscriptHalfDegrees p m d i) (∑ i,2*manuscriptHalfDegrees p m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,2*manuscriptHalfDegrees p m d i)+1)) (Fin m→ZMod p)
        (simplexDimensionCast (sum_twice_manuscriptHalfDegrees p m d hp) f) c)
    (η : (Fin (∑ i,2*manuscriptHalfDegrees p m d i)→(Fin m→ZMod p))→ZMod p)
    (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j=>2*manuscriptHalfDegrees p m d j)
        (productDeficientDegree (Fin m) (fun j=>2*manuscriptHalfDegrees p m d j) i),
      shiftedStaircaseProductCochain p (manuscriptHalfDegrees p m d) A t =
        η t • productCarryCochain p (manuscriptHalfDegrees p m d) +
          productTopCoboundary (ZMod p) (ZMod p) m (fun i=>2*manuscriptHalfDegrees p m d i)
            (fun i=>Nat.mul_pos (Nat.succ_pos 1) (manuscriptHalfDegrees_pos p m d hp i)) v) :
    (p^m)^((p^m-1)*(d+1)) ≤
      4^((p^m-1)*(d+1)) * Nat.factorial (p^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p m d) *
          tverbergPartitionCount ((p^m-1)*(d+1)) (p^m) f := by
  have h := staircase_partition_count_of_product_cohomology p m (manuscriptHalfDegrees p m d)
    hp (manuscriptHalfDegrees_pos p m d hp)
    (simplexDimensionCast (sum_twice_manuscriptHalfDegrees p m d hp) f) A hsupport η hη hcohomology
  rw [primePower_partition_count_eq,tverbergPartitionCount_dimensionCast] at h
  rw [twice_manuscriptHalfDegrees p m d hp,sum_manuscriptDegrees p m d (by omega)] at h
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- The binary specialization uses every actual degree `(d+1)2^i` and yields
the stronger denominator `2^N`, hence also the common `4^N` scale. -/
theorem binary_primePower_count_specialized (m d : ℕ) {D : Type*}
    (f : RealSimplex (Fin ((2^m-1)*(d+1)+1))→D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ZMod 2)
      (∑ i,manuscriptDegrees 2 m d i) (∑ i,manuscriptDegrees 2 m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,manuscriptDegrees 2 m d i)+1)) (Fin m→ZMod 2)
        (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) c)
    (η : (Fin (∑ i,manuscriptDegrees 2 m d i)→(Fin m→ZMod 2))→ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        (manuscriptDegrees 2 m d) (productDeficientDegree (Fin m) (manuscriptDegrees 2 m d) i),
      shiftedBinaryProductCochain (manuscriptDegrees 2 m d) A t =
        η t • productSignCochain (manuscriptDegrees 2 m d) +
          productTopCoboundary (ZMod 2) (ZMod 2) m (manuscriptDegrees 2 m d)
            (manuscriptDegrees_pos 2 m d (by decide)) v) :
    (2^m)^((2^m-1)*(d+1)) ≤
      2^((2^m-1)*(d+1)) * Nat.factorial (2^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 m d) *
          tverbergPartitionCount ((2^m-1)*(d+1)) (2^m) f := by
  have h := binary_staircase_partition_count_of_product_cohomology m (manuscriptDegrees 2 m d)
    (manuscriptDegrees_pos 2 m d (by decide))
    (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) A hsupport η hη hcohomology
  rw [primePower_partition_count_eq,tverbergPartitionCount_dimensionCast,
    sum_manuscriptDegrees 2 m d (by decide)] at h
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- The binary bound in exactly the common scale of the prime-power target. -/
theorem binary_primePower_count_specialized_uniform (m d : ℕ) {D : Type*}
    (f : RealSimplex (Fin ((2^m-1)*(d+1)+1))→D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ZMod 2)
      (∑ i,manuscriptDegrees 2 m d i) (∑ i,manuscriptDegrees 2 m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,manuscriptDegrees 2 m d i)+1)) (Fin m→ZMod 2)
        (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) c)
    (η : (Fin (∑ i,manuscriptDegrees 2 m d i)→(Fin m→ZMod 2))→ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        (manuscriptDegrees 2 m d) (productDeficientDegree (Fin m) (manuscriptDegrees 2 m d) i),
      shiftedBinaryProductCochain (manuscriptDegrees 2 m d) A t =
        η t • productSignCochain (manuscriptDegrees 2 m d) +
          productTopCoboundary (ZMod 2) (ZMod 2) m (manuscriptDegrees 2 m d)
            (manuscriptDegrees_pos 2 m d (by decide)) v) :
    (2^m)^((2^m-1)*(d+1)) ≤
      4^((2^m-1)*(d+1)) * Nat.factorial (2^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 m d) *
          tverbergPartitionCount ((2^m-1)*(d+1)) (2^m) f := by
  apply (binary_primePower_count_specialized m d f A hsupport η hη hcohomology).trans
  gcongr
  norm_num

end AsymptoticSierksma
