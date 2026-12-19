module
public import AsymptoticSierksma.CarryClosed
public import AsymptoticSierksma.CarryCup

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)

@[simp]
theorem OrderedJoinFace.segment_self {M q : ℕ} {K : Type*}
    (σ : OrderedJoinFace M q K) (h : 0+q≤q) : σ.segment 0 q h = σ := by
  ext i <;> simp [OrderedJoinFace.segment]

/-- The ordered cup power of a degree-two cochain, including the degree-zero unit. -/
def evenCupPower (u : OrderedJoinCochain F H N 2) : (k : ℕ) → OrderedJoinCochain F H N (2*k)
  | 0 => ⟨fun _ => 1, by intro σ t; rfl⟩
  | k+1 => cochainDegreeEquiv F H N (by omega : 2+2*k=2*(k+1))
      (orderedCup F H u (evenCupPower u k))

/-- Every power of an actual degree-two cocycle is closed. -/
theorem evenCupPower_closed (u : OrderedJoinCochain F H N 2)
    (hu : joinCoboundary F H N 2 u = 0) (k : ℕ) :
    joinCoboundary F H N (2*k) (evenCupPower F H N u k) = 0 := by
  induction k with
  | zero =>
    apply Subtype.ext
    funext σ
    simp [joinCoboundary_apply, evenCupPower, Fin.sum_univ_succ]
  | succ k ih =>
    rw [evenCupPower,joinCoboundary_degreeEquiv,orderedCup_cocycle F H u _ hu ih,map_zero]

/-- Explicit positive-length power transgression, replacing factors in order. -/
def evenCupPowerPrimitive (u v : OrderedJoinCochain F H N 2)
    (a : OrderedJoinCochain F H N 1) : (k : ℕ) → OrderedJoinCochain F H N (2*k+1)
  | 0 => a
  | k+1 => cochainDegreeEquiv F H N (by omega : 1+(2*k+1)+1=2*(k+1)+1)
      (orderedCupPrimitive F H a v (evenCupPowerPrimitive u v a k) (evenCupPower F H N u (k+1)))

/-- The chosen transgression has exactly the difference of the two cup powers as boundary. -/
theorem evenCupPowerPrimitive_coboundary (u v : OrderedJoinCochain F H N 2)
    (a : OrderedJoinCochain F H N 1)
    (ha : joinCoboundary F H N 1 a=u-v)
    (hu : joinCoboundary F H N 2 u=0) (hv : joinCoboundary F H N 2 v=0) (k : ℕ) :
    joinCoboundary F H N (2*k+1) (evenCupPowerPrimitive F H N u v a k) =
      cochainDegreeEquiv F H N (by omega : 2*(k+1)=2*k+1+1)
        (evenCupPower F H N u (k+1)-evenCupPower F H N v (k+1)) := by
  induction k with
  | zero =>
    apply Subtype.ext
    funext σ
    have hh := congrArg (fun z : OrderedJoinCochain F H N 2 => z σ) ha
    simpa [evenCupPowerPrimitive,evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.castDegree] using hh
  | succ k ih =>
    rw [evenCupPowerPrimitive,joinCoboundary_degreeEquiv]
    have hh := orderedCupPrimitive_coboundary_eq F H a u v
      (evenCupPowerPrimitive F H N u v a k)
      (evenCupPower F H N u (k+1)) (evenCupPower F H N v (k+1)) ha
      (by simpa only [cochainDegreeEquiv_refl, LinearEquiv.refl_apply] using ih) hv (evenCupPower_closed F H N u hu (k+1))
    rw [hh]
    apply Subtype.ext
    funext σ
    simp [evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree]
    rfl

end AsymptoticSierksma
