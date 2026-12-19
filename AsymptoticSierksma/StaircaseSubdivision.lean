module

public import AsymptoticSierksma.StaircaseMap
public import AsymptoticSierksma.StaircaseCancellation

/-! The explicit signed subdivision of each ordered product cell, and its
dual pullback in that degree. The full cellular boundary compatibility is
not asserted here; the certified simplicial-map and local cancellation
lemmas are in `StaircaseMap` and `StaircaseCancellation`. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {n q : I → ℕ} {H : I → Type*}

/-- A staircase simplex in an arbitrary product cell, including proper faces. -/
def staircaseCell (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (w : StaircaseWord q) : OrderedProductFace n (∑ i, q i) H where
  positions t i := (σ i).positions (staircaseVertex w t i)
  monotone_positions i := (σ i).positions.monotone.comp (by
    intro s t hst
    exact staircasePosition_mono w i hst)
  injective_positions := by
    intro s t h
    apply (OrderedProductFace.staircase w (fun i => (σ i).colors)).injective_positions
    funext i
    exact (σ i).positions.injective (congrFun h i)
  colors i t := (σ i).colors (staircaseVertex w t i)
  colors_eq i s t h := congrArg (σ i).colors ((σ i).positions.injective h)

@[simp]
theorem staircaseCell_top (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → H i) :
    staircaseCell (fun i => OrderedJoinFace.top (c i)) w =
      OrderedProductFace.staircase w c := rfl

variable (F : Type*) [Field F]

/-- The integral shuffle signs give the actual signed sum of staircase simplices. -/
def staircaseSubdivisionCell (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) →₀ F :=
  ∑ w : StaircaseWord q, (staircaseSign w : F) •
    Finsupp.single (staircaseCell σ w).toJoin 1

/-- Extend the signed cell subdivision linearly on chains in this product multidegree. -/
def staircaseSubdivision :
    (((i : I) → OrderedJoinFace (n i) (q i) (H i)) →₀ F) →ₗ[F]
      (OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) →₀ F) :=
  Finsupp.linearCombination F (staircaseSubdivisionCell F)

@[simp]
theorem staircaseSubdivision_single (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    staircaseSubdivision F (Finsupp.single σ 1) = staircaseSubdivisionCell F σ := by
  simp [staircaseSubdivision]

/-- The signed sum has at most the manuscript's multinomial number of supported simplices. -/
theorem staircaseSubdivisionCell_support_card_le
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    (staircaseSubdivisionCell F σ).support.card ≤ Nat.multinomial Finset.univ q := by
  classical
  have hsub : (staircaseSubdivisionCell F σ).support ⊆
      Finset.univ.image (fun w : StaircaseWord q => (staircaseCell σ w).toJoin) := by
    intro τ hτ
    by_contra hn
    have hne (w : StaircaseWord q) : (staircaseCell σ w).toJoin ≠ τ := by
      intro he
      exact hn (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he⟩)
    have hz : staircaseSubdivisionCell F σ τ = 0 := by
      simp [staircaseSubdivisionCell, Finsupp.sum_apply, Finsupp.single_apply, hne]
    exact (Finsupp.mem_support_iff.mp hτ) hz
  calc
    _ ≤ (Finset.univ.image (fun w : StaircaseWord q => (staircaseCell σ w).toJoin)).card :=
      Finset.card_le_card hsub
    _ ≤ Fintype.card (StaircaseWord q) := Finset.card_image_le
    _ = Nat.multinomial Finset.univ q := card_staircaseWord q

/-- Evaluation on the signed subdivision, i.e. the actual degreewise cellular pullback. -/
def staircaseCellularPullback :
    (OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) → F) →ₗ[F]
      (((i : I) → OrderedJoinFace (n i) (q i) (H i)) → F) where
  toFun u σ := ∑ w : StaircaseWord q, (staircaseSign w : F) * u (staircaseCell σ w).toJoin
  map_add' u v := by
    funext σ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext σ
    simp [Finset.mul_sum, mul_left_comm]

/-- The cochain formula is exactly evaluation of the chain formula. -/
theorem staircaseCellularPullback_eq_evaluate
    (u : OrderedJoinFace (∑ i, n i) (∑ i, q i) ((i : I) → H i) → F)
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) :
    staircaseCellularPullback F u σ =
      Finsupp.linearCombination F u (staircaseSubdivisionCell F σ) := by
  simp [staircaseCellularPullback, staircaseSubdivisionCell]

variable [∀ i, AddCommGroup (H i)]

@[simp]
theorem staircaseCell_translate (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i))
    (w : StaircaseWord q) (a : (i : I) → H i) :
    (staircaseCell (fun i => (σ i).translate (a i)) w).toJoin =
      (staircaseCell σ w).toJoin.translate a := rfl

/-- The signed degreewise pullback descends to product orbit cochains. -/
theorem staircaseCellularPullback_invariant
    (u : OrderedJoinCochain F ((i : I) → H i) (∑ i, n i) (∑ i, q i))
    (σ : (i : I) → OrderedJoinFace (n i) (q i) (H i)) (a : (i : I) → H i) :
    staircaseCellularPullback F u (fun i => (σ i).translate (a i)) =
      staircaseCellularPullback F u σ := by
  change (∑ w : StaircaseWord q, _) = ∑ w : StaircaseWord q, _
  apply Finset.sum_congr rfl
  intro w hw
  rw [staircaseCell_translate, u.property]

end AsymptoticSierksma
