module
public import AsymptoticSierksma.PrimeCount
public import AsymptoticSierksma.TestMapZeros
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Target ledger. These are propositions, never axioms. The prime targets
are now proved in PrimeSupportedExact and PrimeSierksmaExact. The full
prime-power target is now proved in PrimePowerSierksma. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Carry reference transported to an equal, displayed top dimension. -/
def carryTopReference (p n : ℕ) [Fact p.Prime] (heven : 2*(n/2)=n) :
    OrderedJoinCochain (ZMod p) (ZMod p) n n :=
  cast (congrArg (fun b => OrderedJoinCochain (ZMod p) (ZMod p) b b) heven)
    (carryCupCochain p (n/2))

/-- Exact prime supported-cochain statement, now proved by
`primeSupportedCarryTarget_proved`. A global primitive must
match the reference on every zero-free closed facet. Subtracting its actual
coboundary then gives the supported representative; no Euler representative
is assumed here. This declaration is a target proposition, not a proof. -/
def PrimeSupportedCarryTarget : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (hp : 2 < p),
    let n := (p-1)*(d+1)
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
    ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) n (n-1),
      ∀ w : Fin (n+1) → ZMod p,
        (¬ SuccessfulColoring (Fin (n+1)) (ZMod p) f w) →
        carryTopReference p n (prime_top_dimension_even p d hp) (OrderedJoinFace.top w) =
          topCoboundary (ZMod p) (ZMod p) n
            (Nat.mul_pos (by omega) (Nat.succ_pos d)) v (OrderedJoinFace.top w)

/-- Actual unordered Tverberg partitions of all original labels. -/
def tverbergPartitionCount (n r : ℕ) [NeZero r] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) : ℕ :=
  (successfulColoringPartitions (0 : Fin (n+1)) (0 : Fin r)
    (SuccessfulColoring (Fin (n+1)) (Fin r) f)).card

/-- The exact prime theorem target, now proved by `primeSierksmaTarget_proved`. -/
def PrimeSierksmaTarget : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (hp : 2 < p),
    let n := (p-1)*(d+1)
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
      p^n ≤ 4^n * Nat.factorial (p-1) * tverbergPartitionCount n p f

/-- The requested prime-power theorem with the exact staircase multinomial.
The p=2 case is included. Now proved by primePowerSierksmaTarget_proved;
this proposition is not a custom axiom. -/
def PrimePowerSierksmaTarget : Prop :=
  ∀ (p k d : ℕ) (hp : p.Prime) (_hk : 0 < k),
    letI : NeZero (p^k) := ⟨pow_ne_zero k hp.ne_zero⟩
    let r := p^k
    let n := (r-1)*(d+1)
    let degrees : Fin k → ℕ := fun i => (d+1)*(p-1)*p^i.val
    let S := Nat.multinomial Finset.univ degrees
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
      r^n ≤ 4^n * Nat.factorial (r-1) * S * tverbergPartitionCount n r f

end AsymptoticSierksma
