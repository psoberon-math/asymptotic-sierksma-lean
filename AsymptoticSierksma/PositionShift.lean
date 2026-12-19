module
public import AsymptoticSierksma.GradedCochains
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Translate each position's color independently. -/
def OrderedJoinFace.positionShift {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (s : Fin (N+1) → H) : OrderedJoinFace N q H :=
  ⟨σ.positions, fun i => σ.colors i+s (σ.positions i)⟩

@[simp]
theorem OrderedJoinFace.positionShift_delete {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N (q+1) H) (s : Fin (N+1) → H) (i : Fin (q+2)) :
    (σ.positionShift s).delete i = (σ.delete i).positionShift s := rfl

@[simp]
theorem OrderedJoinFace.positionShift_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (s : Fin (N+1) → H) (t : H) :
    (σ.translate t).positionShift s = (σ.positionShift s).translate t := by
  ext i
  · rfl
  · simp [positionShift, translate, add_right_comm]

/-- Pullback by independent position shifts on genuine quotient cochains. -/
def positionShiftCochain (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) : OrderedJoinCochain F H N q →ₗ[F] OrderedJoinCochain F H N q where
  toFun u := ⟨fun σ => u (σ.positionShift s), by
    intro σ t
    change u ((σ.translate t).positionShift s) = u (σ.positionShift s)
    rw [OrderedJoinFace.positionShift_translate,u.property]⟩
  map_add' u v := rfl
  map_smul' c u := rfl

@[simp]
theorem positionShiftCochain_apply (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) (u : OrderedJoinCochain F H N q) (σ : OrderedJoinFace N q H) :
    positionShiftCochain F H N q s u σ = u (σ.positionShift s) := rfl

/-- Independent shifts commute with the actual signed deletion differential. -/
theorem positionShiftCochain_coboundary (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (s : Fin (N+1) → H) (u : OrderedJoinCochain F H N q) :
    positionShiftCochain F H N (q+1) s (joinCoboundary F H N q u) =
      joinCoboundary F H N q (positionShiftCochain F H N q s u) := by
  apply Subtype.ext
  funext σ
  simp [joinCoboundary_apply]

@[simp]
theorem positionShiftCochain_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    {N q r : ℕ} (s : Fin (N+1) → H) (h : q=r) (u : OrderedJoinCochain F H N q) :
    positionShiftCochain F H N r s (cochainDegreeEquiv F H N h u) =
      cochainDegreeEquiv F H N h (positionShiftCochain F H N q s u) := by
  subst r
  rfl

/-- Root-fixed position shifts act on nonroot words by ordinary pointwise addition. -/
theorem positionShiftCochain_rooted_top (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    (t w : Fin N → H) (u : OrderedJoinCochain F H N N) :
    positionShiftCochain F H N N (Fin.cons 0 t) u (OrderedJoinFace.top (Fin.cons 0 w)) =
      u (OrderedJoinFace.top (Fin.cons 0 (w+t))) := by
  rw [positionShiftCochain_apply]
  apply congrArg (fun σ => u σ)
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    cases i using Fin.cases <;> simp [OrderedJoinFace.positionShift,OrderedJoinFace.top]

end AsymptoticSierksma
