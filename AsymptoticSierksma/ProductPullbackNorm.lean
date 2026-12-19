module
public import AsymptoticSierksma.StaircaseProduct
public import AsymptoticSierksma.StaircaseCochainBridge
public import AsymptoticSierksma.SingleSupportedPrime
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The counting pullback and the signed chain-map pullback are the same
explicit map on the complete spaces of invariant tuple-function cochains. -/
theorem staircaseProductPullback_eq_cochainPullback (F H I : Type*)
    [Field F] [AddCommGroup H] [Fintype I] [LinearOrder I] (n q : I→ℕ) :
    staircaseProductPullback F H n q = staircaseCochainPullback n F q := by
  apply LinearMap.ext
  intro u
  rfl

/-- A genuine original coboundary becomes an arbitrary allowed partial-norm
error after the actual signed staircase map and rooting. -/
theorem staircase_root_coboundary_mem_errors (F H : Type*) [Field F]
    [AddCommGroup H] [Fintype H] (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0<n i)
    (hN : 0<∑i,n i)
    (u : OrderedJoinCochain F (Fin m→H) (∑i,n i) ((∑i,n i)-1)) :
    productRoot F H (Fin m) n
      (staircaseProductPullback F H n n (topCoboundary F (Fin m→H) (∑i,n i) hN u)) ∈
        productRootErrors F H (Fin m) n := by
  rw [staircaseProductPullback_eq_cochainPullback,staircaseCochainPullback_topCoboundary]
  exact productRoot_coboundary_mem_errors F H m n hn _

/-- Independent original-position shifts preserve this true coboundary-to-norm
bridge; no invariance of other tensor factors is required. -/
theorem staircase_root_shifted_coboundary_mem_errors (F H : Type*) [Field F]
    [AddCommGroup H] [Fintype H] (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0<n i)
    (hN : 0<∑i,n i) (s : Fin ((∑i,n i)+1)→(Fin m→H))
    (u : OrderedJoinCochain F (Fin m→H) (∑i,n i) ((∑i,n i)-1)) :
    productRoot F H (Fin m) n
      (staircaseProductPullback F H n n
        (positionShiftCochain F (Fin m→H) (∑i,n i) (∑i,n i) s
          (topCoboundary F (Fin m→H) (∑i,n i) hN u))) ∈
        productRootErrors F H (Fin m) n := by
  rw [positionShiftCochain_topCoboundary]
  exact staircase_root_coboundary_mem_errors F H m n hn hN _

end AsymptoticSierksma
