module

public import AsymptoticSierksma.ProductSupport
public import AsymptoticSierksma.CountingBridge
public import AsymptoticSierksma.StaircaseSubdivision

/-! The exact expanded staircase count, with an explicit partial-norm bridge. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [LinearOrder I] (k : I → ℕ)

/-- One actual signed staircase term and its rooted factor color words. -/
abbrev StaircaseRootedTerm :=
  StaircaseWord (fun i => 2*k i) × (∀ i, Fin (2*k i) → ZMod p)

/-- The exact number of expanded terms, including multiplicities. -/
theorem card_staircaseRootedTerm :
    Fintype.card (StaircaseRootedTerm p k) =
      Nat.multinomial Finset.univ (fun i => 2*k i) * p^(∑ i, 2*k i) := by
  simp only [StaircaseRootedTerm, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, card_staircaseWord, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

/-- The image colors on original nonroot positions of an actual staircase.
The path visits every original position once, by the certified sum-of-positions map. -/
def staircaseRootedWord (q : StaircaseRootedTerm p k) :
    Fin (∑ i, 2*k i) → (I → ZMod p) :=
  fun t i => Fin.cons (α := fun _ : Fin (2*k i+1) => ZMod p) (0 : ZMod p) (q.2 i) (staircaseVertex q.1 t.succ i)

/-- Restoring the fixed root gives precisely the colors of the actual
staircase simplex under the sum-of-positions map. -/
theorem staircaseRootedWord_cons (q : StaircaseRootedTerm p k) :
    Fin.cons (α := fun _ : Fin ((∑ i, 2*k i)+1) => I → ZMod p) (0 : I → ZMod p) (staircaseRootedWord p k q) =
      fun t i => Fin.cons (α := fun _ : Fin (2*k i+1) => ZMod p) (0 : ZMod p) (q.2 i) (staircaseVertex q.1 t i) := by
  funext t i
  cases t using Fin.cases with
  | zero => simp
  | succ t => rfl

/-- The actual signed coefficient read from the original orbit-facet cochain
following an independent shift at each nonroot original position. -/
def staircaseShiftCoefficient
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) (q : StaircaseRootedTerm p k) : ZMod p :=
  (staircaseSign q.1 : ZMod p) *
    A (OrderedJoinFace.top (Fin.cons 0 (staircaseRootedWord p k q+t)))

/-- Rooted signed subdivision, expanded as its actual finite family of words. -/
def staircaseExpandedRoot
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) : RootedProductSpace p k :=
  ∑ q : StaircaseRootedTerm p k,
    staircaseShiftCoefficient p k A t q • rootedProductWord p k q.2

/-- Full finite counting from the explicit supported-cochain/partial-norm
bridge. The partition cardinal is the actual common-image partition count
of the original labeled simplex, and all staircase multiplicities are proved. -/
theorem staircase_partition_count_of_norm_bridge (hp : 2 < p) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (I → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hbridge : ∀ t, ∃ z ∈ rootedProductErrors p k,
      staircaseExpandedRoot p k A t = η t • rootedProductReference p k + z) :
    (p^Fintype.card I : ℚ)^(∑ i, 2*k i) * ((p : ℚ)/4)^(∑ i, 2*k i) ≤
      (Nat.multinomial Finset.univ (fun i => 2*k i) : ℚ) * p^(∑ i, 2*k i) *
        Nat.factorial (p^Fintype.card I-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card := by
  classical
  let support := successfulNonrootWords (∑ i, 2*k i)
    (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)
  have hL (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
      ((p : ℚ)/4)^(∑ i, 2*k i) ≤
        (shiftedHitCount (staircaseRootedWord p k) support t : ℚ) := by
    have h := rooted_product_support_lower_bound p k hp (fun q : StaircaseRootedTerm p k => q.2)
      (staircaseShiftCoefficient p k A t) (η t) (hη t) (hbridge t)
    have hrat := (nat_rank_bound_iff_rational p (∑ i, 2*k i) _).mp h
    have hc := coefficientSupport_card_le_shiftedHitCount (staircaseRootedWord p k) support t
      (staircaseShiftCoefficient p k A t) (by
        intro q hq
        have ha : A (OrderedJoinFace.top (Fin.cons 0 (staircaseRootedWord p k q+t))) ≠ 0 :=
          (mul_ne_zero_iff.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport _ ha⟩)
    exact hrat.trans (by exact_mod_cast hc)
  have h := independent_shift_count (I → ZMod p) (∑ i, 2*k i)
    (staircaseRootedWord p k) support (((p : ℚ)/4)^(∑ i, 2*k i)) hL
  dsimp only [support] at h
  rw [successfulNonrootWords_geometric_card, card_staircaseRootedTerm] at h
  simpa only [Fintype.card_fun, ZMod.card, Nat.cast_mul, Nat.cast_pow, mul_assoc] using h

/-- The same full product count with every denominator removed: the prime
powers contributed by random shifts cancel exactly, leaving the manuscript's
factor `4^N` and its actual multinomial staircase count. -/
theorem staircase_partition_count_cleared (hp : 2 < p) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (I → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hbridge : ∀ t, ∃ z ∈ rootedProductErrors p k,
      staircaseExpandedRoot p k A t = η t • rootedProductReference p k + z) :
    (p^Fintype.card I)^(∑ i, 2*k i) ≤
      4^(∑ i, 2*k i) * Nat.multinomial Finset.univ (fun i => 2*k i) *
        Nat.factorial (p^Fintype.card I-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card := by
  have h := staircase_partition_count_of_norm_bridge p k hp f A hsupport η hη hbridge
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (by norm_num : (0:ℚ)<4) _)] at h
  have hpos : (0 : ℚ) < (p : ℚ)^(∑ i, 2*k i) :=
    pow_pos (by exact_mod_cast (show 0<p by omega)) _
  have hc := (mul_le_mul_iff_right₀ hpos).mp
    (show (p : ℚ)^(∑ i, 2*k i) * (p^Fintype.card I : ℚ)^(∑ i, 2*k i) ≤
      (p : ℚ)^(∑ i, 2*k i) *
        (4^(∑ i, 2*k i) * (Nat.multinomial Finset.univ (fun i => 2*k i) : ℚ) *
          Nat.factorial (p^Fintype.card I-1) *
            (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : I → ZMod p)
              (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (I → ZMod p) f)).card) from by
      convert h using 1 <;> ring)
  exact_mod_cast hc

end AsymptoticSierksma
