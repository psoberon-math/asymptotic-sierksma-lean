module
public import AsymptoticSierksma.EvenCupPower
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
theorem OrderedJoinFace.segment_full {N q r : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (h : q=r) :
    σ.segment 0 r (by omega)=σ.castDegree h := by
  subst r
  exact OrderedJoinFace.segment_self σ _

variable (F H : Type*) [Field F] [AddCommGroup H] (N e : ℕ)

/-- An ordered finite family of positive-degree cup factors. The predecessor
degree e treats both sign factors (e=0) and carry factors (e=1). -/
def uniformCupFamily : (n : ℕ) → (Fin n → OrderedJoinCochain F H N (e+1)) →
    OrderedJoinCochain F H N ((e+1)*n)
  | 0, _ => ⟨fun _ => 1,by intro σ t; rfl⟩
  | n+1,u => cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
      (orderedCup F H (u 0) (uniformCupFamily n (fun i => u i.succ)))

/-- A finite ordered product of actual cocycles is closed. -/
theorem uniformCupFamily_closed (n : ℕ) (u : Fin n → OrderedJoinCochain F H N (e+1))
    (hu : ∀ i, joinCoboundary F H N (e+1) (u i)=0) :
    joinCoboundary F H N ((e+1)*n) (uniformCupFamily F H N e n u)=0 := by
  induction n with
  | zero =>
    apply Subtype.ext
    funext σ
    simp [joinCoboundary_apply,uniformCupFamily,Fin.sum_univ_succ]
  | succ n ih =>
    rw [uniformCupFamily,joinCoboundary_degreeEquiv,
      orderedCup_cocycle F H _ _ (hu 0) (ih _ (fun i => hu i.succ)),map_zero]

/-- The explicit finite transgression replaces the first factor, then
continues in order; the full degree sign is retained. -/
def uniformCupFamilyPrimitive : (n : ℕ) →
    (Fin (n+1) → OrderedJoinCochain F H N (e+1)) →
    (Fin (n+1) → OrderedJoinCochain F H N (e+1)) →
    (Fin (n+1) → OrderedJoinCochain F H N e) →
    OrderedJoinCochain F H N ((e+1)*n+e)
  | 0,_,_,a => cochainDegreeEquiv F H N (by simp) (a 0)
  | n+1,u,v,a => cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
      (orderedCupPrimitive F H (a 0) (v 0)
        (uniformCupFamilyPrimitive n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ))
        (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
          (uniformCupFamily F H N e (n+1) (fun i => u i.succ))))

/-- Exact finite cup-product transgression, with independently chosen
primitives for the factors and no extra factorwise invariance premise. -/
theorem uniformCupFamilyPrimitive_coboundary (n : ℕ)
    (u v : Fin (n+1) → OrderedJoinCochain F H N (e+1))
    (a : Fin (n+1) → OrderedJoinCochain F H N e)
    (ha : ∀ i, joinCoboundary F H N e (a i)=u i-v i)
    (hu : ∀ i, joinCoboundary F H N (e+1) (u i)=0)
    (hv : ∀ i, joinCoboundary F H N (e+1) (v i)=0) :
    joinCoboundary F H N ((e+1)*n+e) (uniformCupFamilyPrimitive F H N e n u v a)=
      cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) u-uniformCupFamily F H N e (n+1) v) := by
  induction n with
  | zero =>
    rw [uniformCupFamilyPrimitive,joinCoboundary_degreeEquiv,ha]
    apply Subtype.ext
    funext σ
    simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,uniformCupFamily,
      cochainDegreeEquiv_apply,orderedCup_apply,OrderedJoinFace.segment_castDegree]
    have hs := OrderedJoinFace.segment_full σ (by simp : (e+1)*0+e+1=e+1)
    simpa only [hs,OrderedJoinFace.castDegree,mul_one]
  | succ n ih =>
    rw [uniformCupFamilyPrimitive,joinCoboundary_degreeEquiv]
    have h := orderedCupPrimitive_coboundary_eq F H (a 0) (u 0) (v 0)
      (uniformCupFamilyPrimitive F H N e n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ))
      (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) (fun i => u i.succ)))
      (cochainDegreeEquiv F H N (by simp only [Nat.mul_succ]; omega)
        (uniformCupFamily F H N e (n+1) (fun i => v i.succ)))
      (ha 0)
      (by rw [ih _ _ _ (fun i => ha i.succ) (fun i => hu i.succ) (fun i => hv i.succ),map_sub])
      (hv 0)
      (by rw [joinCoboundary_degreeEquiv,uniformCupFamily_closed F H N e _ _ (fun i => hu i.succ),map_zero])
    rw [h]
    apply Subtype.ext
    funext σ
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,map_sub,Submodule.coe_sub,Pi.sub_apply,
      orderedCup_apply,OrderedJoinFace.segment_castDegree]
    rfl

end AsymptoticSierksma
