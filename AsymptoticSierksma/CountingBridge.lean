module

public import AsymptoticSierksma.ShiftCount
public import AsymptoticSierksma.GeometricPartitionCount
public import AsymptoticSierksma.RootedSupport

/-! From supported evaluations and independent shifts to actual unordered partitions. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Successful full colorings with their fixed root omitted. -/
def successfulNonrootWords {C : Type*} [Fintype C] [Zero C] (N : ℕ)
    (Success : (Fin (N+1) → C) → Prop) : Finset (Fin N → C) := by
  classical
  exact Finset.univ.filter fun w => Success (Fin.cons 0 w)

/-- Removing or adjoining the fixed root preserves the exact support count. -/
theorem successfulNonrootWords_card {C : Type*} [Fintype C] [Zero C] (N : ℕ)
    (Success : (Fin (N+1) → C) → Prop) :
    (successfulNonrootWords N Success).card =
      (rootedSuccessfulColorings (0 : Fin (N+1)) (0 : C) Success).card := by
  classical
  apply Finset.card_bij (fun (w : Fin N → C) _ =>
    Fin.cons (α := fun _ : Fin (N+1) => C) (0 : C) w)
  · intro w hw
    simp only [rootedSuccessfulColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rfl, (Finset.mem_filter.mp hw).2⟩
  · intro w hw v hv he
    funext i
    exact congrFun he i.succ
  · intro c hc
    have hc' : c 0 = 0 ∧ Success c := by
      simpa only [rootedSuccessfulColorings, Finset.mem_filter, Finset.mem_univ, true_and] using hc
    refine ⟨Fin.tail c, ?_, ?_⟩
    · simp only [successfulNonrootWords, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [← hc'.1, Fin.cons_self_tail] using hc'.2
    · rw [← hc'.1, Fin.cons_self_tail]

/-- The geometric support cardinal is the exact factorial multiple of the
number of actual unordered successful partitions of all original labels. -/
theorem successfulNonrootWords_geometric_card {C D : Type*} [Fintype C] [Zero C]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D) :
    (successfulNonrootWords N (SuccessfulColoring (Fin (N+1)) C f)).card =
      Nat.factorial (Fintype.card C-1) *
        (successfulColoringPartitions (0 : Fin (N+1)) (0 : C)
          (SuccessfulColoring (Fin (N+1)) C f)).card := by
  rw [successfulNonrootWords_card]
  exact geometric_rootedColorings_card (Fin (N+1)) C f 0 0

/-- Exact shift counting followed by the factorial count of actual unordered
geometric partitions. The sole support condition is checked on each shifted word. -/
theorem evaluated_shift_partition_count
    {F C D V I : Type*} [Field F] [AddCommGroup C] [Fintype C] [DecidableEq C]
    [AddCommGroup V] [Module F V] [Fintype I]
    (N n : ℕ) (f : RealSimplex (Fin (N+1)) → D)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (terms : I → V)
    (hterms : ∀ i, (E (terms i)).rank ≤ 1)
    (word : I → (Fin N → C)) (c : (Fin N → C) → I → F) (η : (Fin N → C) → F)
    (hη : ∀ t, η t ≠ 0)
    (hvalue : ∀ t, E (∑ i, c t i • terms i) = η t • 1)
    (hsupport : ∀ t i, c t i ≠ 0 →
      SuccessfulColoring (Fin (N+1)) C f (Fin.cons 0 (word i+t))) :
    (Fintype.card C)^N * n ≤ Fintype.card I * Nat.factorial (Fintype.card C-1) *
      (successfulColoringPartitions (0 : Fin (N+1)) (0 : C)
        (SuccessfulColoring (Fin (N+1)) C f)).card := by
  classical
  have h := evaluated_shift_count_bound n E terms hterms word
    (successfulNonrootWords N (SuccessfulColoring (Fin (N+1)) C f)) c η hη hvalue
    (by intro t i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport t i hi⟩)
  rw [successfulNonrootWords_geometric_card] at h
  simpa only [Fintype.card_fun, Fintype.card_fin, mul_assoc] using h

/-- The complete single-cyclic-factor counting argument, conditional only
on the displayed supported-cochain bridge for the actual map f. Every cochain
relation uses the genuine alternating face differential, and the conclusion
counts actual unordered partitions of the original labeled simplex. -/
theorem prime_partition_count_of_supported_cochains (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : (Fin (2*k) → ZMod p) → OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : (Fin (2*k) → ZMod p) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t = η t • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hsupport : ∀ t w, u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)) ≠ 0 →
      SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 (w+t))) :
    ((p : ℚ)/4)^(2*k) ≤ (Nat.factorial (p-1) : ℚ) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card := by
  classical
  let support := successfulNonrootWords (2*k)
    (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)
  have hL (t : Fin (2*k) → ZMod p) :
      ((p : ℚ)/4)^(2*k) ≤ (shiftedHitCount (fun w => w) support t : ℚ) := by
    have h := rooted_carry_support_lower_bound_rational p k hp hk (u t) (η t) (hη t)
      (hcohomology t)
    have hs := coefficientSupport_card_le_shiftedHitCount (fun w => w) support t
      (fun w => u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)))
      (by intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport t w hw⟩)
    exact h.trans (by exact_mod_cast hs)
  have h := independent_shift_count (ZMod p) (2*k) (fun w => w) support
    (((p : ℚ)/4)^(2*k)) hL
  dsimp only [support] at h
  rw [successfulNonrootWords_geometric_card] at h
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul] at h
  have hpos : (0 : ℚ) < (p : ℚ)^(2*k) := pow_pos (by exact_mod_cast (show 0<p by omega)) _
  apply (mul_le_mul_iff_right₀ hpos).mp
  simpa only [mul_assoc] using h

end AsymptoticSierksma
