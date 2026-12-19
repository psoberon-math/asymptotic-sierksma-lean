module
public import AsymptoticSierksma.AffineBoundedDensity
public import AsymptoticSierksma.AffineBoundedTransfer
@[expose] public section
namespace AsymptoticSierksma

/-- Prime Tverberg count with an upper bound of d+1 on each block,
for every finite indexed affine configuration at the critical size. -/
theorem affine_bounded_prime_count (p d : ℕ) [Fact p.Prime]
    (x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ) :
    p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*
      boundedTverbergPartitionCount ((p-1)*(d+1)) p (d+1) x :=
  affine_bounded_prime_of_dense p d (dense_affine_no_oversized_success p d
    (Fact.out : p.Prime).one_lt) x
end AsymptoticSierksma
