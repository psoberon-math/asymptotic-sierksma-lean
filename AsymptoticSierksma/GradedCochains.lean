module
public import AsymptoticSierksma.OrderedCup
public import AsymptoticSierksma.TopCoboundary
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Changing only the displayed dimension of an ordered face. -/
def OrderedJoinFace.castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) : OrderedJoinFace N r H := h ▸ σ

@[simp]
theorem OrderedJoinFace.segment_castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) (a b : ℕ) (hab : a+b≤r) :
    (σ.castDegree h).segment a b hab = σ.segment a b (by omega) := by
  subst r
  rfl

@[simp]
theorem cochainDegreeEquiv_apply (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    {q r : ℕ} (h : q=r) (u : OrderedJoinCochain F H N q) (σ : OrderedJoinFace N r H) :
    cochainDegreeEquiv F H N h u σ = u (σ.castDegree h.symm) := by
  subst r
  rfl

@[simp]
theorem cochainDegreeEquiv_refl (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ)
    (h : q=q) : cochainDegreeEquiv F H N h = LinearEquiv.refl F (OrderedJoinCochain F H N q) := rfl

/-- The graded Leibniz equality, with only the necessary natural-number
parenthesization transport displayed explicitly. -/
theorem orderedCup_leibniz (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    joinCoboundary F H N (r+s) (orderedCup F H u v) =
      cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1)
        (orderedCup F H (joinCoboundary F H N r u) v) +
      (-1 : F)^r • orderedCup F H u (joinCoboundary F H N s v) := by
  apply Subtype.ext
  funext σ
  rw [orderedCup_leibniz_apply]
  change _ = cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1)
    (orderedCup F H (joinCoboundary F H N r u) v) σ +
    (-1 : F)^r * orderedCup F H u (joinCoboundary F H N s v) σ
  simp only [cochainDegreeEquiv_apply, orderedCup_apply, OrderedJoinFace.segment_castDegree]
  ring

/-- Grading transport commutes with the genuine cochain differential. -/
theorem joinCoboundary_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    {N q r : ℕ} (h : q=r) (u : OrderedJoinCochain F H N q) :
    joinCoboundary F H N r (cochainDegreeEquiv F H N h u) =
      cochainDegreeEquiv F H N (congrArg (fun n=>n+1) h) (joinCoboundary F H N q u) := by
  subst r
  rfl

/-- A coboundary times a cocycle is the coboundary of the actual cup product. -/
theorem orderedCup_coboundary_left (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s)
    (hv : joinCoboundary F H N s v = 0) :
    cochainDegreeEquiv F H N (by omega : r+s+1=(r+1)+s)
      (joinCoboundary F H N (r+s) (orderedCup F H a v)) =
        orderedCup F H (joinCoboundary F H N r a) v := by
  apply Subtype.ext
  funext σ
  simp only [cochainDegreeEquiv_apply]
  rw [joinCoboundary_apply]
  change joinCoboundaryRaw F H (orderedCupRaw a v) (σ.castDegree _) = _
  rw [orderedCupRaw_leibniz]
  have hv' (τ : OrderedJoinFace N (s+1) H) : joinCoboundaryRaw F H v τ = 0 :=
    congrArg (fun c : OrderedJoinCochain F H N (s+1) => c τ) hv
  rw [hv', mul_zero, add_zero]
  simp only [orderedCup_apply, OrderedJoinFace.segment_castDegree]
  rfl

/-- The explicit two-factor transgression: replace the first factor, then
the second, with the degree sign required by the Leibniz identity. -/
def orderedCupPrimitive (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v : OrderedJoinCochain F H N (s+1)) : OrderedJoinCochain F H N (r+s+1) :=
  orderedCup F H a v + (-1 : F)^(r+1) •
    cochainDegreeEquiv F H N (by omega : (r+1)+s=r+s+1) (orderedCup F H u' b)

/-- Exact cup-product transgression on every ordered face. The hypotheses
are actual cocycle and coboundary equations, and the primitive is explicit. -/
theorem orderedCupPrimitive_coboundary (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v v' : OrderedJoinCochain F H N (s+1))
    (ha : joinCoboundary F H N r a = u-u')
    (hb : joinCoboundary F H N s b = v-v')
    (hu' : joinCoboundary F H N (r+1) u' = 0)
    (hv : joinCoboundary F H N (s+1) v = 0)
    (σ : OrderedJoinFace N (r+s+2) H) :
    joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) σ =
      u (σ.segment 0 (r+1) (by omega))* v (σ.segment (r+1) (s+1) (by omega)) -
        u' (σ.segment 0 (r+1) (by omega))* v' (σ.segment (r+1) (s+1) (by omega)) := by
  simp only [orderedCupPrimitive, map_add, map_smul, joinCoboundary_degreeEquiv]
  change joinCoboundary F H N (r+(s+1)) (orderedCup F H a v) σ +
    (-1 : F)^(r+1) *
      (cochainDegreeEquiv F H N _
        (joinCoboundary F H N ((r+1)+s) (orderedCup F H u' b))) σ = _
  rw [orderedCup_leibniz_apply, cochainDegreeEquiv_apply, orderedCup_leibniz_apply]
  rw [ha, hb, hu', hv]
  simp only [OrderedJoinFace.segment_castDegree]
  change (u (σ.segment 0 (r+1) (by omega))-u' (σ.segment 0 (r+1) (by omega))) *
      v (σ.segment (r+1) (s+1) (by omega)) + (-1 : F)^r *
      a (σ.segment 0 r (by omega)) * 0 +
    (-1 : F)^(r+1) * (0 * b (σ.segment (r+2) s (by omega)) +
      (-1 : F)^(r+1) * u' (σ.segment 0 (r+1) (by omega)) *
        (v (σ.segment (r+1) (s+1) (by omega))-v' (σ.segment (r+1) (s+1) (by omega)))) = _
  have hsign : (-1 : F)^(r+1) * (-1 : F)^(r+1) = 1 := by
    rw [← mul_pow]; simp
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  simp_rw [← mul_assoc]
  rw [hsign]
  ring

/-- Exact two-factor telescoping in the invariant quotient cochain spaces. -/
theorem orderedCupPrimitive_coboundary_eq (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (a : OrderedJoinCochain F H N r)
    (u u' : OrderedJoinCochain F H N (r+1)) (b : OrderedJoinCochain F H N s)
    (v v' : OrderedJoinCochain F H N (s+1))
    (ha : joinCoboundary F H N r a = u-u')
    (hb : joinCoboundary F H N s b = v-v')
    (hu' : joinCoboundary F H N (r+1) u' = 0)
    (hv : joinCoboundary F H N (s+1) v = 0) :
    joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) =
      cochainDegreeEquiv F H N (by omega : (r+1)+(s+1)=r+s+2)
        (orderedCup F H u v - orderedCup F H u' v') := by
  apply Subtype.ext
  funext σ
  change joinCoboundary F H N (r+s+1) (orderedCupPrimitive F H a u' b v) σ = _
  rw [orderedCupPrimitive_coboundary F H a u u' b v v' ha hb hu' hv]
  simp only [map_sub]
  change _ = cochainDegreeEquiv F H N _ (orderedCup F H u v) σ -
    cochainDegreeEquiv F H N _ (orderedCup F H u' v') σ
  simp only [cochainDegreeEquiv_apply, orderedCup_apply, OrderedJoinFace.segment_castDegree]

end AsymptoticSierksma
