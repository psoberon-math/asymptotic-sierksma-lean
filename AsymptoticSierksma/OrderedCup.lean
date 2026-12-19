module
public import AsymptoticSierksma.OrderedJoinComplex
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The consecutive face from vertex s through vertex s+r, with inherited
position ordering. Adjacent cup-product factors share their endpoint. -/
def OrderedJoinFace.segment {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (s r : ℕ) (h : s+r ≤ q) : OrderedJoinFace N r H where
  positions := (OrderEmbedding.ofStrictMono
    (fun i : Fin (r+1) => (⟨s+i.val, by omega⟩ : Fin (q+1)))
    (by intro i j hij; exact Nat.add_lt_add_left hij s)).trans σ.positions
  colors := fun i => σ.colors ⟨s+i.val, by omega⟩

@[simp]
theorem OrderedJoinFace.segment_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) (s r : ℕ) (h : s+r≤q) :
    (σ.translate t).segment s r h = (σ.segment s r h).translate t := rfl

/-- The Alexander--Whitney ordered cup formula. -/
def orderedCupRaw {F H : Type*} [Field F] {N r s : ℕ}
    (u : OrderedJoinFace N r H → F) (v : OrderedJoinFace N s H → F)
    (σ : OrderedJoinFace N (r+s) H) : F :=
  u (σ.segment 0 r (by omega)) * v (σ.segment r s le_rfl)

/-- The ordered cup product of invariant quotient cochains. -/
def orderedCup (F H : Type*) [Field F] [AddCommGroup H] {N r s : ℕ}
    (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    OrderedJoinCochain F H N (r+s) :=
  ⟨orderedCupRaw u v, by
    intro σ t
    simp only [orderedCupRaw, OrderedJoinFace.segment_translate]
    rw [u.property, v.property]⟩

@[simp]
theorem orderedCup_apply (F H : Type*) [Field F] [AddCommGroup H] {N r s : ℕ}
    (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (σ : OrderedJoinFace N (r+s) H) :
    orderedCup F H u v σ = u (σ.segment 0 r (by omega))* v (σ.segment r s le_rfl) := rfl

/-- Splitting a finite sum at the chosen cup-product endpoint. -/
theorem sum_fin_split_at {M : Type*} [AddCommMonoid M] (r s : ℕ)
    (f : Fin (r+s+2) → M) :
    (∑ i, f i) =
      (∑ i : Fin (r+1), f ⟨i.val, by omega⟩) +
        ∑ j : Fin (s+1), f ⟨r+1+j.val, by omega⟩ := by
  have h : r+s+2=(r+1)+(s+1) := by omega
  rw [← Equiv.sum_comp (finCongr h.symm) f, Fin.sum_univ_add]
  rfl

lemma segment_delete_left {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (r+1)) :
    (σ.delete ⟨i.val, by omega⟩).segment 0 r (by omega) =
      (σ.segment 0 (r+1) (by omega)).delete i.castSucc := by
  have hi (j : Fin (r+1)) :
      (⟨i.val, by omega⟩ : Fin (r+s+2)).succAbove (⟨j.val, by omega⟩ : Fin (r+s+1)) =
        (⟨(i.castSucc.succAbove j).val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, not_true_eq_false]
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_left_back {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (r+1)) :
    (σ.delete ⟨i.val, by omega⟩).segment r s le_rfl =
      σ.segment (r+1) s (by omega) := by
  have hi (j : Fin (s+1)) :
      (⟨i.val, by omega⟩ : Fin (r+s+2)).succAbove ⟨r+j.val, Nat.add_lt_add_left j.isLt r⟩ =
        (⟨r+1+j.val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_right_front {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (s+1)) :
    (σ.delete ⟨r+1+i.val, by omega⟩).segment 0 r (by omega) =
      σ.segment 0 r (by omega) := by
  have hi (j : Fin (r+1)) :
      (⟨r+1+i.val, by omega⟩ : Fin (r+s+2)).succAbove (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.le_add_right r s) 1)⟩ : Fin (r+s+1)) =
        (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right r s) 1) (Nat.le_succ _))⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_delete_right {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) (i : Fin (s+1)) :
    (σ.delete ⟨r+1+i.val, by omega⟩).segment r s le_rfl =
      (σ.segment r (s+1) (by omega)).delete i.succ := by
  have hi (j : Fin (s+1)) :
      (⟨r+1+i.val, by omega⟩ : Fin (r+s+2)).succAbove ⟨r+j.val, Nat.add_lt_add_left j.isLt r⟩ =
        (⟨r+(i.succ.succAbove j).val, by omega⟩ : Fin (r+s+2)) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
      <;> omega
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete,
      RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.coe_succAboveOrderEmb,
      Nat.zero_add] using congrArg σ.positions (hi j)
  · funext j
    simpa only [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.zero_add] using congrArg σ.colors (hi j)

lemma segment_front_delete_last {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) :
    (σ.segment 0 (r+1) (by omega)).delete (Fin.last (r+1)) =
      σ.segment 0 r (by omega) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, RelEmbedding.trans_apply,
      OrderEmbedding.coe_ofStrictMono]
  · funext j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete]

lemma segment_back_delete_zero {N r s : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (r+s+1) H) :
    (σ.segment r (s+1) (by omega)).delete 0 =
      σ.segment (r+1) s (by omega) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext; intro j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, RelEmbedding.trans_apply,
      OrderEmbedding.coe_ofStrictMono, Nat.add_comm, Nat.add_left_comm]
  · funext j
    simp [OrderedJoinFace.segment, OrderedJoinFace.delete, Nat.add_comm, Nat.add_left_comm]

/-- The full Leibniz rule, with its actual degree sign, for the ordered
Alexander--Whitney cup formula and alternating deletion differential. -/
theorem orderedCupRaw_leibniz {F H : Type*} [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinFace N r H → F) (v : OrderedJoinFace N s H → F)
    (σ : OrderedJoinFace N (r+s+1) H) :
    joinCoboundaryRaw F H (orderedCupRaw u v) σ =
      joinCoboundaryRaw F H u (σ.segment 0 (r+1) (by omega)) *
        v (σ.segment (r+1) s (by omega)) +
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        joinCoboundaryRaw F H v (σ.segment r (s+1) (by omega)) := by
  rw [joinCoboundaryRaw, sum_fin_split_at r s]
  simp only [orderedCupRaw, segment_delete_left, segment_delete_left_back,
    segment_delete_right_front, segment_delete_right]
  conv_rhs =>
    arg 1; arg 1
    rw [joinCoboundaryRaw, Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2; arg 2
    rw [joinCoboundaryRaw, Fin.sum_univ_succ]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul,
    segment_front_delete_last, segment_back_delete_zero, Fin.val_castSucc]
  have hs : (∑ j : Fin (s+1), (-1 : F)^(r+1+j.val) *
        (u (σ.segment 0 r (by omega)) *
          v ((σ.segment r (s+1) (by omega)).delete j.succ))) =
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        ∑ j : Fin (s+1), (-1 : F)^j.succ.val *
          v ((σ.segment r (s+1) (by omega)).delete j.succ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show r+1+j.val=r+j.succ.val by simp only [Fin.val_succ]; omega, pow_add]
    ring
  rw [hs]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, pow_succ]
  ring

/-- The Leibniz identity for invariant orbit-cell cochains, evaluated on an
actual ordered face. -/
theorem orderedCup_leibniz_apply (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (σ : OrderedJoinFace N (r+s+1) H) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) σ =
      joinCoboundary F H N r u (σ.segment 0 (r+1) (by omega)) *
        v (σ.segment (r+1) s (by omega)) +
      (-1 : F)^r * u (σ.segment 0 r (by omega)) *
        joinCoboundary F H N s v (σ.segment r (s+1) (by omega)) :=
  orderedCupRaw_leibniz u v σ

/-- The cup product of genuine quotient cocycles is a cocycle. -/
theorem orderedCup_cocycle (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (hu : joinCoboundary F H N r u = 0) (hv : joinCoboundary F H N s v = 0) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) = 0 := by
  apply Subtype.ext
  funext σ
  change joinCoboundary F H N (r+s) (orderedCup F H u v) σ = 0
  rw [orderedCup_leibniz_apply, hu, hv]
  simp

@[simp]
theorem orderedCup_add_left (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u₁ u₂ : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    orderedCup F H (u₁+u₂) v = orderedCup F H u₁ v + orderedCup F H u₂ v := by
  apply Subtype.ext
  funext σ
  exact add_mul _ _ _

@[simp]
theorem orderedCup_add_right (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v₁ v₂ : OrderedJoinCochain F H N s) :
    orderedCup F H u (v₁+v₂) = orderedCup F H u v₁ + orderedCup F H u v₂ := by
  apply Subtype.ext
  funext σ
  exact mul_add _ _ _

end AsymptoticSierksma
