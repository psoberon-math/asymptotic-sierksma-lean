module
public import AsymptoticSierksma.TensorTranslation
public import Mathlib.Order.Fin.Basic

/-! Ordered faces of a join of color sets, its simultaneous translation
quotient cochains, and the actual alternating face differential. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A q-face has q+1 increasing positions and one color at each position. -/
@[ext]
structure OrderedJoinFace (N q : ℕ) (H : Type*) where
  positions : Fin (q+1) ↪o Fin (N+1)
  colors : Fin (q+1) → H

namespace OrderedJoinFace
variable {N q : ℕ} {H : Type*}

/-- Deleting the indexed vertex, with the inherited increasing order. -/
def delete (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) : OrderedJoinFace N q H where
  positions := i.succAboveOrderEmb.trans σ.positions
  colors := fun j => σ.colors (i.succAbove j)

/-- The top face with its usual position order. -/
def top (w : Fin (N+1) → H) : OrderedJoinFace N N H :=
  ⟨(OrderIso.refl _).toOrderEmbedding, w⟩

variable [AddCommGroup H]

/-- Simultaneous translation preserves positions and all face orientations. -/
def translate (σ : OrderedJoinFace N q H) (t : H) : OrderedJoinFace N q H :=
  ⟨σ.positions, fun j => σ.colors j+t⟩

@[simp]
theorem translate_colors (σ : OrderedJoinFace N q H) (t : H) (j : Fin (q+1)) :
    (σ.translate t).colors j = σ.colors j+t := rfl

@[simp]
theorem translate_zero (σ : OrderedJoinFace N q H) : σ.translate 0 = σ := by
  cases σ; simp [translate]

@[simp]
theorem translate_add (σ : OrderedJoinFace N q H) (s t : H) :
    (σ.translate s).translate t = σ.translate (s+t) := by
  ext j <;> simp [translate, add_assoc]

@[simp]
theorem delete_translate (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) (t : H) :
    (σ.translate t).delete i = (σ.delete i).translate t := rfl

@[simp]
theorem translate_top (w : Fin (N+1) → H) (t : H) :
    (top w).translate t = top (fun j => w j+t) := rfl

/-- The translation action on every nonempty ordered face is free. -/
theorem translate_eq_self_iff (σ : OrderedJoinFace N q H) (t : H) :
    σ.translate t = σ ↔ t = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun τ => τ.colors 0) h
    change σ.colors 0+t=σ.colors 0 at hc
    exact add_left_cancel (hc.trans (add_zero _).symm)
  · rintro rfl
    exact translate_zero σ

end OrderedJoinFace

variable (F H : Type*) [Field F] [AddCommGroup H]

/-- Cochains of the ordered orbit-cell quotient: precisely those functions
on ordered faces which are invariant under simultaneous color translation. -/
def orderedJoinCochains (N q : ℕ) : Submodule F (OrderedJoinFace N q H → F) where
  carrier := {u | ∀ σ t, u (σ.translate t) = u σ}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv σ t
    change u (σ.translate t) + v (σ.translate t) = u σ + v σ
    rw [hu σ t, hv σ t]
  smul_mem' := by
    intro c u hu σ t
    change c • u (σ.translate t) = c • u σ
    rw [hu σ t]

abbrev OrderedJoinCochain (N q : ℕ) := ↥(orderedJoinCochains F H N q)

instance (N q : ℕ) : CoeFun (OrderedJoinCochain F H N q) (fun _ => OrderedJoinFace N q H → F) :=
  ⟨fun u => u.val⟩

/-- The genuine signed deletion formula on all ordered faces. -/
def joinCoboundaryRaw {N q : ℕ} (u : OrderedJoinFace N q H → F)
    (σ : OrderedJoinFace N (q+1) H) : F :=
  ∑ i : Fin (q+2), (-1 : F)^i.val * u (σ.delete i)

/-- The alternating differential descends to the orbit-cell quotient. -/
def joinCoboundary (N q : ℕ) :
    OrderedJoinCochain F H N q →ₗ[F] OrderedJoinCochain F H N (q+1) where
  toFun u := ⟨joinCoboundaryRaw F H u, by
    intro σ t
    apply Finset.sum_congr rfl
    intro i hi
    rw [OrderedJoinFace.delete_translate, u.property]
    ⟩
  map_add' u v := by
    apply Subtype.ext
    funext σ
    simp [joinCoboundaryRaw, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply Subtype.ext
    funext σ
    simp [joinCoboundaryRaw, Finset.mul_sum, mul_left_comm]

@[simp]
theorem joinCoboundary_apply (N q : ℕ) (u : OrderedJoinCochain F H N q)
    (σ : OrderedJoinFace N (q+1) H) :
    joinCoboundary F H N q u σ = ∑ i : Fin (q+2), (-1 : F)^i.val* u (σ.delete i) := rfl

end AsymptoticSierksma
