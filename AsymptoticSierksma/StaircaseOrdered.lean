module

public import AsymptoticSierksma.StaircaseCochain

/-! Transfer between ordered join cochains and the vertex-list calculation. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem eraseIdx_ofFn_succAbove {V : Type*} {n : ℕ}
    (w : Fin (n+1) → V) (t : Fin (n+1)) :
    (List.ofFn w).eraseIdx t.val = List.ofFn (fun j : Fin n => w (t.succAbove j)) := by
  apply List.ext_getElem
  · have ht : t.val < (List.ofFn w).length := by
      simpa only [List.length_ofFn] using t.isLt
    rw [List.length_eraseIdx_of_lt ht, List.length_ofFn, List.length_ofFn]
    omega
  · intro j hj hj'
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    split_ifs with h
    · simp only [List.getElem_ofFn, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, h, ite_true]
      rfl
    · simp only [List.getElem_ofFn, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, h, ite_false]
      rfl

/-- An ordered face encoded by its actual ordered list of position-color vertices. -/
def orderedJoinVertexList {N q : ℕ} {H : Type*} (σ : OrderedJoinFace N q H) :
    List (Fin (N+1) × H) := List.ofFn (fun t => (σ.positions t, σ.colors t))

theorem orderedJoinVertexList_injective {N q : ℕ} {H : Type*} :
    Function.Injective (@orderedJoinVertexList N q H) := by
  intro σ τ h
  have hf := List.ofFn_inj.mp h
  apply OrderedJoinFace.ext
  · ext t
    exact congrArg (fun f : Fin (q+1) → Fin (N+1) × H => (f t).1.val) hf
  · funext t
    exact congrArg (fun f : Fin (q+1) → Fin (N+1) × H => (f t).2) hf

@[simp]
theorem orderedJoinVertexList_delete {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+1) H) (t : Fin (q+2)) :
    orderedJoinVertexList (σ.delete t) = (orderedJoinVertexList σ).eraseIdx t.val := by
  change List.ofFn (fun j => (σ.positions (t.succAbove j), σ.colors (t.succAbove j))) = _
  exact (eraseIdx_ofFn_succAbove (fun j => (σ.positions j, σ.colors j)) t).symm

/-- Every ordered-face cochain extends to vertex lists; invalid lists get zero. -/
def orderedJoinListCochain {N q : ℕ} {H M : Type*} [Zero M]
    (u : OrderedJoinFace N q H → M) : List (Fin (N+1) × H) → M :=
  Function.extend orderedJoinVertexList u (fun _ => 0)

@[simp]
theorem orderedJoinListCochain_apply {N q : ℕ} {H M : Type*} [Zero M]
    (u : OrderedJoinFace N q H → M) (σ : OrderedJoinFace N q H) :
    orderedJoinListCochain u (orderedJoinVertexList σ) = u σ :=
  orderedJoinVertexList_injective.extend_apply u _ σ

theorem listCoboundary_orderedJoinListCochain {N q : ℕ} {H M : Type*} [AddCommGroup M]
    (u : OrderedJoinFace N q H → M) (σ : OrderedJoinFace N (q+1) H) :
    listCoboundary (orderedJoinListCochain u) (orderedJoinVertexList σ) =
      ∑ t : Fin (q+2), (-1 : ℤ)^t.val • u (σ.delete t) := by
  unfold listCoboundary
  have hlen : (orderedJoinVertexList σ).length = q+2 := List.length_ofFn
  apply Fintype.sum_equiv (finCongr hlen)
  intro t
  have he : (orderedJoinVertexList σ).eraseIdx t.val =
      orderedJoinVertexList (σ.delete ((finCongr hlen) t)) := by
    rw [orderedJoinVertexList_delete]
    rfl
  rw [he, orderedJoinListCochain_apply]
  rfl

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {n q : I → ℕ} {H : I → Type*}

/-- The actual summed-position and tuple-color map, extended to all lattice vectors. -/
def productCellVertexMap (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (v : I → ℕ) : Fin ((∑ i, n i)+1) × ((i : I) → H i) :=
  (⟨∑ i, ((σ i).positions (Fin.ofNat (q i+1) (v i))).val,
    Nat.lt_succ_of_le (Finset.sum_le_sum (fun i _ =>
      Nat.le_of_lt_succ ((σ i).positions (Fin.ofNat (q i+1) (v i))).isLt))⟩,
   fun i => (σ i).colors (Fin.ofNat (q i+1) (v i)))

/-- On every staircase path this extension is exactly the manuscript's ordered face map. -/
theorem productCellVertexMap_staircase
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) (w : StaircaseWord q) :
    (listStaircaseVertices (List.ofFn w.val)).map (productCellVertexMap σ) =
      orderedJoinVertexList (staircaseCell σ w).toJoin := by
  rw [listStaircaseVertices_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext t
  apply Prod.ext
  · apply Fin.ext
    simp only [Function.comp_apply, productCellVertexMap,
      staircaseCell, OrderedProductFace.toJoin, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
    rfl
  · funext i
    simp only [Function.comp_apply, productCellVertexMap, staircaseCell,
      OrderedProductFace.toJoin, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

/-- The previously defined ordered-cell pullback is exactly the signed
list pullback used in the full boundary calculation. -/
theorem staircaseCellularPullback_eq_list (F : Type*) [Field F]
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (u : OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) → F) :
    staircaseCellularPullback F u σ =
      staircaseListPullback q (productCellVertexMap σ) (orderedJoinListCochain u) := by
  change (∑ w : StaircaseWord q, _) = ∑ l : StaircaseList q, _
  apply Fintype.sum_equiv (staircaseListEquiv q).symm
  intro w
  change (staircaseSign w : F) * u (staircaseCell σ w).toJoin =
    staircaseListSign (List.ofFn w.val) •
      orderedJoinListCochain u ((listStaircaseVertices (List.ofFn w.val)).map (productCellVertexMap σ))
  rw [productCellVertexMap_staircase, orderedJoinListCochain_apply]
  exact Int.cast_smul_eq_zsmul F (staircaseSign w) (u (staircaseCell σ w).toJoin)

end AsymptoticSierksma
