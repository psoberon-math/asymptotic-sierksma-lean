module

public import AsymptoticSierksma.StaircaseOrdered
public import AsymptoticSierksma.ProductDifferential

/-! The signed staircase pullback on actual product cells. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

@[simp]
theorem OrderedJoinFace.positions_castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) (t : Fin (r+1)) :
    (σ.castDegree h).positions t = σ.positions (t.cast (by omega)) := by
  subst r
  rfl

@[simp]
theorem OrderedJoinFace.colors_castDegree {N q r : ℕ} {H : Type*} (h : q=r)
    (σ : OrderedJoinFace N q H) (t : Fin (r+1)) :
    (σ.castDegree h).colors t = σ.colors (t.cast (by omega)) := by
  subst r
  rfl

@[simp]
theorem fin_cast_ofNat_succ {b c : ℕ} (h : b+1=c+1) (v : ℕ) :
    (Fin.ofNat (b+1) v).cast h = Fin.ofNat (c+1) v := by
  have he : b=c := by omega
  subst c
  rfl

theorem fin_ofNat_skip (b v : ℕ) (hv : v≤b) (j : Fin (b+2)) :
    Fin.ofNat (b+2) (if v<j.val then v else v+1) =
      j.succAbove (Fin.ofNat (b+1) v) := by
  apply Fin.ext
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : v<b+1)]
  split_ifs with h
  · simp only [Fin.val_castSucc, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : v<b+2), Nat.mod_eq_of_lt (by omega : v<b+1)]
  · simp only [Fin.val_succ, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : v+1<b+2), Nat.mod_eq_of_lt (by omega : v<b+1)]

theorem deleteTopFace_positions_ofNat {H : Type*} {b : ℕ} (hb : 0<b)
    (σ : OrderedJoinFace b b H) (j : Fin (b+1)) (v : ℕ) (hv : v≤b-1) :
    (deleteTopFace hb σ j).positions (Fin.ofNat (b-1+1) v) =
      σ.positions (Fin.ofNat (b+1) (if v<j.val then v else v+1)) := by
  cases b with
  | zero => omega
  | succ b =>
    simpa [deleteTopFace, OrderedJoinFace.castDegree,
      OrderedJoinFace.delete] using
      congrArg σ.positions (fin_ofNat_skip b v hv j).symm

theorem deleteTopFace_colors_ofNat {H : Type*} {b : ℕ} (hb : 0<b)
    (σ : OrderedJoinFace b b H) (j : Fin (b+1)) (v : ℕ) (hv : v≤b-1) :
    (deleteTopFace hb σ j).colors (Fin.ofNat (b-1+1) v) =
      σ.colors (Fin.ofNat (b+1) (if v<j.val then v else v+1)) := by
  cases b with
  | zero => omega
  | succ b =>
    simpa [deleteTopFace, OrderedJoinFace.castDegree,
      OrderedJoinFace.delete] using
      congrArg σ.colors (fin_ofNat_skip b v hv j).symm

variable {I H : Type*} [Fintype I] [LinearOrder I]
variable (n : I → ℕ) (hn : ∀i,0<n i)

/-- Deleting a product face is exactly the skipped-coordinate map on its
bounded lattice vertices, including both original positions and colors. -/
theorem productCellVertexMap_skip (σ : ProductJoinCell n n H) (a : I)
    (j : Fin (n a+1)) (v : I → ℕ)
    (hv : ∀i, v i ≤ productDeficientDegree I n a i) :
    productCellVertexMap σ (skipCoordinate a j.val v) =
      productCellVertexMap (productDeleteTopCell H I n hn σ a j) v := by
  have hp (i : I) :
      (productDeleteTopCell H I n hn σ a j i).positions
        (Fin.ofNat (productDeficientDegree I n a i+1) (v i)) =
      (σ i).positions (Fin.ofNat (n i+1) (skipCoordinate a j.val v i)) := by
    by_cases hi : i=a
    · subst i
      have hv' : v a ≤ n a-1 := by simpa [productDeficientDegree] using hv a
      simp only [productDeleteTopCell_self, OrderedJoinFace.positions_castDegree, fin_cast_ofNat_succ]
      simpa [productDeficientDegree, skipCoordinate] using
        deleteTopFace_positions_ofNat (hn a) (σ a) j (v a) hv'
    · simp only [productDeleteTopCell_ne H I n hn σ a j i hi,
        OrderedJoinFace.positions_castDegree, fin_cast_ofNat_succ]
      simp [hi, skipCoordinate]
  have hc (i : I) :
      (productDeleteTopCell H I n hn σ a j i).colors
        (Fin.ofNat (productDeficientDegree I n a i+1) (v i)) =
      (σ i).colors (Fin.ofNat (n i+1) (skipCoordinate a j.val v i)) := by
    by_cases hi : i=a
    · subst i
      have hv' : v a ≤ n a-1 := by simpa [productDeficientDegree] using hv a
      simp only [productDeleteTopCell_self, OrderedJoinFace.colors_castDegree, fin_cast_ofNat_succ]
      simpa [productDeficientDegree, skipCoordinate] using
        deleteTopFace_colors_ofNat (hn a) (σ a) j (v a) hv'
    · simp only [productDeleteTopCell_ne H I n hn σ a j i hi,
        OrderedJoinFace.colors_castDegree, fin_cast_ofNat_succ]
      simp [hi, skipCoordinate]
  apply Prod.ext
  · apply Fin.ext
    exact Finset.sum_congr rfl (fun i _ => congrArg Fin.val (hp i).symm)
  · funext i
    exact (hc i).symm

/-- The restricted vertex map agrees with the actual product face on every
shorter staircase path. -/
theorem productCellVertexMap_skip_path (σ : ProductJoinCell n n H) (a : I)
    (j : Fin (n a+1)) (l : StaircaseList (productDeficientDegree I n a)) :
    (listStaircaseVertices l.val).map (productCellVertexMap σ ∘ skipCoordinate a j.val) =
      (listStaircaseVertices l.val).map
        (productCellVertexMap (productDeleteTopCell H I n hn σ a j)) := by
  apply List.map_congr_left
  intro v hv
  apply productCellVertexMap_skip n hn σ a j v
  intro i
  rw [← l.property i]
  exact listStaircaseVertices_le_count l.val v hv i

/-- The exact product-cell boundary formula with arbitrary list cochains. -/
theorem staircase_product_list_coboundary {M : Type*} [AddCommGroup M]
    (hN : 0 < ∑ i, n i) (σ : ProductJoinCell n n H)
    (u : List (Fin ((∑ i, n i)+1) × (I → H)) → M) :
    staircaseListPullback n (productCellVertexMap σ) (listCoboundary u) =
      ∑ a : I, ∑ j : Fin (n a+1),
        (-1 : ℤ)^((∑ i ∈ Finset.univ.filter (fun i => i<a), n i)+j.val) •
          staircaseListPullback (productDeficientDegree I n a)
            (productCellVertexMap (productDeleteTopCell H I n hn σ a j)) u := by
  rw [staircase_pullback_coboundary n hN]
  let e : {i : I // 0<n i} ≃ I :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun i => ⟨⟨i,hn i⟩,rfl⟩⟩
  apply Fintype.sum_equiv e
  intro a
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  change (∑ l : StaircaseList (productDeficientDegree I n a.val), _) = _
  apply Finset.sum_congr rfl
  intro l hl
  rw [productCellVertexMap_skip_path n hn σ a.val j l]
  rfl

@[simp]
theorem orderedJoinVertexList_castDegree {N q r : ℕ} {J : Type*}
    (h : q=r) (σ : OrderedJoinFace N q J) :
    orderedJoinVertexList (σ.castDegree h) = orderedJoinVertexList σ := by
  subst r
  rfl

/-- Degree transport in an actual cellular pullback does not change its
vertex-list evaluation. -/
theorem staircaseCellularPullback_cast_eq_list (F : Type*) [Field F]
    {q : I → ℕ} {r : ℕ} (h : (∑i,q i)=r)
    (σ : (i : I) → OrderedJoinFace (n i) (q i) H)
    (u : OrderedJoinFace (∑ i,n i) r (I → H) → F) :
    staircaseCellularPullback F (fun τ => u (τ.castDegree h)) σ =
      staircaseListPullback q (productCellVertexMap σ) (orderedJoinListCochain u) := by
  change (∑w : StaircaseWord q, _) = ∑l : StaircaseList q, _
  apply Fintype.sum_equiv (staircaseListEquiv q).symm
  intro w
  change (staircaseSign w : F) * u ((staircaseCell σ w).toJoin.castDegree h) =
    staircaseListSign (List.ofFn w.val) • orderedJoinListCochain u
      ((listStaircaseVertices (List.ofFn w.val)).map (productCellVertexMap σ))
  rw [productCellVertexMap_staircase,
    ← orderedJoinVertexList_castDegree h (staircaseCell σ w).toJoin,
    orderedJoinListCochain_apply]
  exact Int.cast_smul_eq_zsmul F (staircaseSign w) _

theorem listCoboundary_orderedJoinListCochain_top {N : ℕ} (hN : 0<N)
    {J M : Type*} [AddCommGroup M]
    (u : OrderedJoinFace N (N-1) J → M) (σ : OrderedJoinFace N N J) :
    listCoboundary (orderedJoinListCochain u) (orderedJoinVertexList σ) =
      ∑t : Fin (N+1), (-1 : ℤ)^t.val • u (deleteTopFace hN σ t) := by
  cases N with
  | zero => omega
  | succ N =>
    simpa [deleteTopFace, OrderedJoinFace.castDegree] using
      listCoboundary_orderedJoinListCochain u σ

/-- Pulling back the genuine top differential gives the list differential
on the same ordered simplices. -/
theorem staircaseCellularPullback_topCoboundary_eq_list (F : Type*) [Field F]
    [AddCommGroup H] (hN : 0 < ∑i,n i)
    (u : OrderedJoinCochain F (I → H) (∑i,n i) ((∑i,n i)-1))
    (σ : ProductJoinCell n n H) :
    staircaseCellularPullback F (topCoboundary F (I → H) (∑i,n i) hN u) σ =
      staircaseListPullback n (productCellVertexMap σ)
        (listCoboundary (orderedJoinListCochain (u : _ → F))) := by
  change (∑w : StaircaseWord n, _) = ∑l : StaircaseList n, _
  apply Fintype.sum_equiv (staircaseListEquiv n).symm
  intro w
  change (staircaseSign w : F) *
      topCoboundary F (I → H) (∑i,n i) hN u (staircaseCell σ w).toJoin =
    staircaseListSign (List.ofFn w.val) •
      listCoboundary (orderedJoinListCochain (u : _ → F))
        ((listStaircaseVertices (List.ofFn w.val)).map (productCellVertexMap σ))
  rw [productCellVertexMap_staircase,
    listCoboundary_orderedJoinListCochain_top hN,
    topCoboundary_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, staircaseSign]

include hn in
/-- Decreasing one positive factor decreases the total dimension by one. -/
theorem sum_productDeficientDegree (a : I) :
    (∑i,productDeficientDegree I n a i) = (∑i,n i)-1 := by
  classical
  simp only [productDeficientDegree]
  rw [Finset.sum_update_of_mem (Finset.mem_univ a)]
  have h := Finset.sum_erase_add Finset.univ n (Finset.mem_univ a)
  have ha := hn a
  rw [Finset.sdiff_singleton_eq_erase]
  omega

/-- The manuscript's signed staircase pullback as a map on the complete
spaces of invariant ordered-join and product-cell cochains. -/
def staircaseCochainPullback (F : Type*) [Field F] [AddCommGroup H] (q : I → ℕ) :
    OrderedJoinCochain F (I → H) (∑i,n i) (∑i,q i) →ₗ[F]
      ProductJoinCochain F H I n q where
  toFun u := ⟨staircaseCellularPullback F u, fun σ t =>
    staircaseCellularPullback_invariant F u σ t⟩
  map_add' u v := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_add u v
  map_smul' c u := by
    apply Subtype.ext
    exact (staircaseCellularPullback F).map_smul c u

@[simp]
theorem staircaseCochainPullback_apply (F : Type*) [Field F] [AddCommGroup H]
    (q : I → ℕ) (u : OrderedJoinCochain F (I → H) (∑i,n i) (∑i,q i))
    (σ : ProductJoinCell n q H) :
    staircaseCochainPullback n F q u σ = staircaseCellularPullback F u σ := rfl

/-- The same pullback on the summand with one deficient factor, with the
unique equality of total degrees transported explicitly. -/
def staircaseDeficientPullback (F : Type*) [Field F] [AddCommGroup H] (a : I) :
    OrderedJoinCochain F (I → H) (∑i,n i) ((∑i,n i)-1) →ₗ[F]
      ProductJoinCochain F H I n (productDeficientDegree I n a) :=
  (staircaseCochainPullback n F (productDeficientDegree I n a)).comp
    (cochainDegreeEquiv F (I → H) (∑i,n i)
      (sum_productDeficientDegree n hn a).symm).toLinearMap

theorem staircaseDeficientPullback_eq_list (F : Type*) [Field F] [AddCommGroup H]
    (a : I) (u : OrderedJoinCochain F (I → H) (∑i,n i) ((∑i,n i)-1))
    (σ : ProductJoinCell n (productDeficientDegree I n a) H) :
    staircaseDeficientPullback n hn F a u σ =
      staircaseListPullback (productDeficientDegree I n a) (productCellVertexMap σ)
        (orderedJoinListCochain (u : _ → F)) := by
  change staircaseCellularPullback F
    (cochainDegreeEquiv F (I → H) (∑i,n i)
      (sum_productDeficientDegree n hn a).symm u) σ = _
  have he : (cochainDegreeEquiv F (I → H) (∑i,n i)
      (sum_productDeficientDegree n hn a).symm u : _ → F) =
      fun τ => u (τ.castDegree (sum_productDeficientDegree n hn a)) := by
    funext τ
    rw [cochainDegreeEquiv_apply]
  rw [he]
  exact staircaseCellularPullback_cast_eq_list n F _ σ (u : _ → F)

/-- The full signed staircase map is a cochain map for the actual product
cellular differential, including all Koszul signs. -/
theorem staircaseCochainPullback_topCoboundary (F H : Type*) [Field F]
    [AddCommGroup H] [Fintype H] (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0<n i)
    (hN : 0 < ∑i,n i)
    (u : OrderedJoinCochain F (Fin k → H) (∑i,n i) ((∑i,n i)-1)) :
    staircaseCochainPullback n F n (topCoboundary F (Fin k → H) (∑i,n i) hN u) =
      productTopCoboundary F H k n hn (fun a => staircaseDeficientPullback n hn F a u) := by
  apply Subtype.ext
  funext σ
  change staircaseCellularPullback F
      (topCoboundary F (Fin k → H) (∑i,n i) hN u) σ = _
  rw [staircaseCellularPullback_topCoboundary_eq_list n F hN u σ,
    staircase_product_list_coboundary n hn hN,
    productTopCoboundary_apply]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro j hj
  rw [staircaseDeficientPullback_eq_list n hn F a]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.sum_filter]

end AsymptoticSierksma
