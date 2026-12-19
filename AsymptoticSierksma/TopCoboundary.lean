module
public import AsymptoticSierksma.RootedCochains
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Transport only the displayed degree of a quotient cochain. -/
def cochainDegreeEquiv (F H : Type*) [Field F] [AddCommGroup H] (N : ℕ)
    {q r : ℕ} (h : q=r) : OrderedJoinCochain F H N q ≃ₗ[F] OrderedJoinCochain F H N r :=
  h ▸ LinearEquiv.refl F (OrderedJoinCochain F H N q)

/-- The genuine top coboundary in a positive-dimensional ordered join. -/
def topCoboundary (F H : Type*) [Field F] [AddCommGroup H] (b : ℕ) (hb : 0<b) :
    OrderedJoinCochain F H b (b-1) →ₗ[F] OrderedJoinCochain F H b b :=
  (cochainDegreeEquiv F H b (Nat.sub_add_cancel (by omega : 1≤b))).toLinearMap.comp
    (joinCoboundary F H b (b-1))

/-- Rooting an actual top coboundary gives a norm for every positive degree. -/
theorem rooted_topCoboundary_is_norm (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) (hb : 0<b) (v : OrderedJoinCochain F H b (b-1)) :
    ∃ z : ColorTensor F (Fin b) H,
      rootedTensor F H b (topCoboundary F H b hb v) =
        ∑ t : H, colorTensorTranslation F H (Fin b) t z := by
  cases b with
  | zero => omega
  | succ b =>
    simpa only [topCoboundary, Nat.succ_sub_one, cochainDegreeEquiv,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp] using
      rooted_coboundary_is_norm F H b v

end AsymptoticSierksma
