module
public import AsymptoticSierksma.CountingBridge
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Integer form of the prime count, with the supported-cochain premises explicit. -/
theorem prime_partition_count_denominator_cleared (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : (Fin (2*k) → ZMod p) → OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : (Fin (2*k) → ZMod p) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t = η t • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hsupport : ∀ t w, u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)) ≠ 0 →
      SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 (w+t))) :
    p^(2*k) ≤ 4^(2*k) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card) := by
  apply (nat_rank_bound_iff_rational p (2*k) _).mpr
  simpa only [Nat.cast_mul] using
    prime_partition_count_of_supported_cochains p k hp hk f u η hη hcohomology hsupport

/-- The actual top dimension of the prime deleted join is even. -/
theorem prime_top_dimension_even (p d : ℕ) [Fact p.Prime] (hp : 2 < p) :
    2 * (((p-1)*(d+1))/2) = (p-1)*(d+1) := by
  have he := (Fact.out : Nat.Prime p).even_sub_one (by omega : p ≠ 2)
  obtain ⟨a, ha⟩ := he
  rw [ha, show (a+a)*(d+1) = 2*(a*(d+1)) by ring]
  omega

end AsymptoticSierksma
