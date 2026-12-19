module

public import AsymptoticSierksma.StaircaseCounting
public import AsymptoticSierksma.ProductCochains
public import AsymptoticSierksma.ProductRoot
public import AsymptoticSierksma.PositionShift

/-! The actual signed cellular pullback, as a cochain on product orbit cells. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F H : Type*) [Field F] [AddCommGroup H]
  {I : Type*} [Fintype I] [LinearOrder I]

/-- Signed staircase pullback into all invariant product-cell cochains. -/
def staircaseProductPullback (N q : I → ℕ) :
    OrderedJoinCochain F (I → H) (∑ i, N i) (∑ i, q i) →ₗ[F]
      ProductJoinCochain F H I N q where
  toFun u := ⟨staircaseCellularPullback F u,
    staircaseCellularPullback_invariant F u⟩
  map_add' u v := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_add u.val v.val
  map_smul' c u := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_smul c u.val

@[simp] theorem staircaseProductPullback_apply (N q : I → ℕ)
    (u : OrderedJoinCochain F (I → H) (∑ i, N i) (∑ i, q i))
    (σ : ProductJoinCell N q H) :
    staircaseProductPullback F H N q u σ =
      ∑ path : StaircaseWord q, (staircaseSign path : F) * u (staircaseCell σ path).toJoin := rfl

/-- Apply the root-fixed independent original-position shift before taking
the actual signed cellular staircase pullback. -/
def shiftedStaircaseProductCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
    ProductJoinCochain (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i) :=
  staircaseProductPullback (ZMod p) (ZMod p) (fun i => 2*k i) (fun i => 2*k i)
    (positionShiftCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i) (Fin.cons 0 t) A)

/-- Every rooted product-cell coefficient is exactly the signed sum of
original cochain values already used in the finite counting argument. -/
theorem shiftedStaircaseProductCochain_rooted (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) (w : ∀ i, Fin (2*k i) → ZMod p) :
    shiftedStaircaseProductCochain p k A t
      (fun i => OrderedJoinFace.top (Fin.cons (0 : ZMod p) (w i))) =
      ∑ path : StaircaseWord (fun i => 2*k i), staircaseShiftCoefficient p k A t (path,w) := by
  unfold shiftedStaircaseProductCochain
  rw [staircaseProductPullback_apply]
  apply Finset.sum_congr rfl
  intro path hpath
  rw [staircaseCell_top, OrderedProductFace.staircase_toJoin]
  have he := staircaseRootedWord_cons p k (path,w)
  rw [← he, positionShiftCochain_rooted_top]
  rfl

/-- Rooting the actual shifted cellular pullback is exactly the expanded
signed word family used in the finite double count. -/
theorem productRoot_shiftedStaircase (p : ℕ) [Fact p.Prime] (k : I → ℕ)
    (A : OrderedJoinCochain (ZMod p) (I → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (t : Fin (∑ i, 2*k i) → (I → ZMod p)) :
    productRoot (ZMod p) (ZMod p) I (fun i => 2*k i)
      (shiftedStaircaseProductCochain p k A t) = staircaseExpandedRoot p k A t := by
  rw [productRoot_apply]
  simp_rw [shiftedStaircaseProductCochain_rooted, Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold staircaseExpandedRoot
  rw [Fintype.sum_prod_type]
  rfl

/-- The actual product cochain of the explicit winding cup factors. -/
def productCarryCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ) :
    ProductJoinCochain (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i) :=
  productCochainEquiv (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => 2*k i)
    (PiTensorProduct.tprod (ZMod p) (fun i => carryCupCochain p (k i)))

/-- The product reference is identified before applying any evaluator. -/
theorem productRoot_productCarryCochain (p : ℕ) [Fact p.Prime] (k : I → ℕ) :
    productRoot (ZMod p) (ZMod p) I (fun i => 2*k i) (productCarryCochain p k) =
      rootedProductReference p k :=
  productRoot_reference (ZMod p) (ZMod p) I (fun i => 2*k i) (fun i => carryCupCochain p (k i))

/-- Full product counting conditional only on a precise supported-cochain
bridge: the actual shifted cellular pullback is cohomologous, by the genuine
signed product-cell differential, to a nonzero multiple of the winding product.
The conclusion counts actual unordered geometric partitions of original labels. -/
theorem staircase_partition_count_of_product_cohomology (p m : ℕ) [Fact p.Prime]
    (k : Fin m → ℕ) (hp : 2 < p) (hk : ∀ i, 0 < k i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i, 2*k i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (Fin m → ZMod p) (∑ i, 2*k i) (∑ i, 2*k i))
    (hsupport : ∀ c, A (OrderedJoinFace.top c) ≠ 0 →
      SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (Fin m → ZMod p) f c)
    (η : (Fin (∑ i, 2*k i) → (Fin m → ZMod p)) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : ∀ i, ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j => 2*k j) (productDeficientDegree (Fin m) (fun j => 2*k j) i),
      shiftedStaircaseProductCochain p k A t = η t • productCarryCochain p k +
        productTopCoboundary (ZMod p) (ZMod p) m (fun i => 2*k i)
          (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v) :
    (p^m)^(∑ i, 2*k i) ≤
      4^(∑ i, 2*k i) * Nat.multinomial Finset.univ (fun i => 2*k i) *
        Nat.factorial (p^m-1) *
          (successfulColoringPartitions (0 : Fin ((∑ i, 2*k i)+1)) (0 : Fin m → ZMod p)
            (SuccessfulColoring (Fin ((∑ i, 2*k i)+1)) (Fin m → ZMod p) f)).card := by
  have h := staircase_partition_count_cleared p k hp f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod p) (ZMod p) m (fun i => 2*k i)
      (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    refine ⟨productRoot (ZMod p) (ZMod p) (Fin m) (fun i => 2*k i) δv, ?_, ?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod p) (ZMod p) m (fun i => 2*k i)
        (fun i => Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    · rw [← productRoot_shiftedStaircase, hv, map_add, map_smul, productRoot_productCarryCochain]
  )
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
