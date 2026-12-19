module

public import AsymptoticSierksma.StaircaseCount
public import AsymptoticSierksma.OrderedJoin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The sum-of-positions simplicial map on the triangulated product. The
deletion identity below proves its cochain-map property. The signed top-cell
staircase sum is also defined explicitly; compatibility of that sum with the
cellular product boundary is a separate shuffle-cancellation target. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An ordered simplex of the staircase triangulation of a product of joins.
Positions are monotone in every factor and distinct globally; a repeated
factor position carries the same color. -/
structure OrderedProductFace (n : I → ℕ) (q : ℕ) (H : I → Type*) where
  positions : Fin (q+1) → ((i : I) → Fin (n i+1))
  monotone_positions : ∀ i, Monotone (fun t => positions t i)
  injective_positions : Function.Injective positions
  colors : (i : I) → Fin (q+1) → H i
  colors_eq : ∀ i s t, positions s i = positions t i → colors i s = colors i t

namespace OrderedProductFace
variable {n : I → ℕ} {q : ℕ} {H : I → Type*}

/-- The inherited ordered face obtained by deleting a vertex. -/
def delete (σ : OrderedProductFace n (q+1) H) (j : Fin (q+2)) :
    OrderedProductFace n q H where
  positions t := σ.positions (j.succAbove t)
  monotone_positions i := (σ.monotone_positions i).comp (Fin.strictMono_succAbove j).monotone
  injective_positions := σ.injective_positions.comp j.succAbove_right_injective
  colors i t := σ.colors i (j.succAbove t)
  colors_eq i _s _t h := σ.colors_eq i _ _ h

omit [DecidableEq I] in
theorem strictMono_positionSum (σ : OrderedProductFace n q H) :
    StrictMono (fun t => ∑ i, (σ.positions t i).val) := by
  intro s t hst
  have hle (i : I) : (σ.positions s i).val ≤ (σ.positions t i).val :=
    σ.monotone_positions i hst.le
  have hne : σ.positions s ≠ σ.positions t := fun h =>
    (ne_of_lt hst) (σ.injective_positions h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply Finset.sum_lt_sum (fun i _ => hle i)
  exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h))⟩

/-- The manuscript's vertex formula defines an honest ordered join simplex. -/
def toJoin (σ : OrderedProductFace n q H) :
    OrderedJoinFace (∑ i, n i) q ((i : I) → H i) where
  positions := OrderEmbedding.ofStrictMono
    (fun t => ⟨∑ i, (σ.positions t i).val,
      Nat.lt_succ_of_le (Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (σ.positions t i).isLt))⟩)
    (σ.strictMono_positionSum)
  colors t i := σ.colors i t

omit [DecidableEq I] in
/-- Summed positions commute exactly with deleting a vertex. -/
@[simp]
theorem toJoin_delete (σ : OrderedProductFace n (q+1) H) (j : Fin (q+2)) :
    (σ.delete j).toJoin = σ.toJoin.delete j := by
  rfl

/-- A full path with chosen factor colors is a simplex of the product triangulation. -/
def staircase (w : StaircaseWord n) (c : (i : I) → Fin (n i+1) → H i) :
    OrderedProductFace n (∑ i, n i) H where
  positions := staircaseVertex w
  monotone_positions i := by
    intro s t hst
    exact staircasePosition_mono w i hst
  injective_positions := by
    intro s t h
    apply Fin.ext
    have he := congrArg (fun v : (i : I) → Fin (n i+1) => ∑ i, (v i).val) h
    simpa only [staircaseVertex, sum_staircasePosition w s.val (Nat.le_of_lt_succ s.isLt),
      sum_staircasePosition w t.val (Nat.le_of_lt_succ t.isLt)] using he
  colors i t := c i (staircaseVertex w t i)
  colors_eq i s t h := congrArg (c i) h

@[simp]
theorem staircase_toJoin (w : StaircaseWord n)
    (c : (i : I) → Fin (n i+1) → H i) :
    (staircase w c).toJoin = OrderedJoinFace.top
      (fun t i => c i (staircaseVertex w t i)) := by
  apply OrderedJoinFace.ext
  · ext t
    exact congrArg Fin.val (staircaseImagePosition_eq w t)
  · rfl

variable [∀ i, AddCommGroup (H i)]

/-- Simultaneous translation by the product color group. -/
def translate (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    OrderedProductFace n q H where
  positions := σ.positions
  monotone_positions := σ.monotone_positions
  injective_positions := σ.injective_positions
  colors i t := σ.colors i t+a i
  colors_eq i s t h := congrArg (· + a i) (σ.colors_eq i s t h)

omit [DecidableEq I] in
@[simp]
theorem toJoin_translate (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    (σ.translate a).toJoin = σ.toJoin.translate a := rfl

end OrderedProductFace

variable (F : Type*) [Field F]
variable (n : I → ℕ) (H : I → Type*)

/-- Precomposition with the actual simplicial map, on ordered product cochains. -/
def staircaseSimplicialPullback (q : ℕ) :
    (OrderedJoinFace (∑ i, n i) q ((i : I) → H i) → F) →ₗ[F]
      (OrderedProductFace n q H → F) where
  toFun u σ := u σ.toJoin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The alternating cochain differential on the product triangulation. -/
def productSimplicialCoboundary {q : ℕ} (u : OrderedProductFace n q H → F)
    (σ : OrderedProductFace n (q+1) H) : F :=
  ∑ j : Fin (q+2), (-1 : F)^j.val * u (σ.delete j)

variable [∀ i, AddCommGroup (H i)]

omit [DecidableEq I] [∀ i, AddCommGroup (H i)] in
/-- The sum-of-positions pullback commutes with the genuine signed face differential. -/
theorem staircaseSimplicialPullback_coboundary (q : ℕ)
    (u : OrderedJoinFace (∑ i, n i) q ((i : I) → H i) → F) :
    staircaseSimplicialPullback F n H (q+1) (joinCoboundaryRaw F ((i : I) → H i) u) =
      productSimplicialCoboundary F n H (staircaseSimplicialPullback F n H q u) := by
  rfl

omit [DecidableEq I] in
/-- Orbit cochains pull back to orbit cochains for the product color group. -/
theorem staircaseSimplicialPullback_invariant (q : ℕ)
    (u : OrderedJoinCochain F ((i : I) → H i) (∑ i, n i) q)
    (σ : OrderedProductFace n q H) (a : (i : I) → H i) :
    staircaseSimplicialPullback F n H q u (σ.translate a) =
      staircaseSimplicialPullback F n H q u σ := by
  exact u.property σ.toJoin a

end AsymptoticSierksma
