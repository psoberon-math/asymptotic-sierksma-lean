module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic

/-! Integral augmented ordered-list chains. These are the actual alternating
deletion chains before passing to the normalized (degenerate-free) quotient.
Their cone identity supplies signed barycentric subdivision directly. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

abbrev OrderedListChain (V : Type*) := List V →₀ ℤ

def orderedListCone {V : Type*} (v : V) : OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.lmapDomain ℤ ℤ (List.cons v)

@[simp] theorem orderedListCone_single {V : Type*} (v : V) (l : List V) (a : ℤ) :
    orderedListCone v (Finsupp.single l a) = Finsupp.single (v::l) a := by
  simp [orderedListCone]

/-- The empty list is the augmented degree -1 generator. -/
def orderedListBoundaryWord {V : Type*} : List V → OrderedListChain V
  | [] => 0
  | v::l => Finsupp.single l 1 - orderedListCone v (orderedListBoundaryWord l)

def orderedListBoundary (V : Type*) : OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.linearCombination ℤ orderedListBoundaryWord

@[simp] theorem orderedListBoundary_single {V : Type*} (l : List V) (a : ℤ) :
    orderedListBoundary V (Finsupp.single l a) = a • orderedListBoundaryWord l := by
  simp [orderedListBoundary]

/-- The signed cone contraction, including augmented degree zero. -/
theorem orderedListBoundary_cone {V : Type*} (v : V) (z : OrderedListChain V) :
    orderedListBoundary V (orderedListCone v z) =
      z - orderedListCone v (orderedListBoundary V z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l a =>
    simp only [orderedListCone_single, orderedListBoundary_single, orderedListBoundaryWord,
      smul_sub, map_smul]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem orderedListBoundaryWord_squared {V : Type*} (l : List V) :
    orderedListBoundary V (orderedListBoundaryWord l) = 0 := by
  induction l with
  | nil => simp [orderedListBoundaryWord]
  | cons v l ih =>
    rw [orderedListBoundaryWord, map_sub, orderedListBoundary_single, one_smul,
      orderedListBoundary_cone, ih, map_zero, sub_zero, sub_self]

/-- Genuine alternating deletion squares to zero on every integral chain. -/
theorem orderedListBoundary_squared {V : Type*} (z : OrderedListChain V) :
    orderedListBoundary V (orderedListBoundary V z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single l a => simp [orderedListBoundaryWord_squared]

/-- Vertex maps act on actual list chains, including possible degeneracies. -/
def orderedListChainMap {V W : Type*} (f : V → W) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain W :=
  Finsupp.lmapDomain ℤ ℤ (List.map f)

@[simp] theorem orderedListChainMap_single {V W : Type*} (f : V → W)
    (l : List V) (a : ℤ) :
    orderedListChainMap f (Finsupp.single l a) = Finsupp.single (l.map f) a := by
  simp [orderedListChainMap]

theorem orderedListChainMap_cone {V W : Type*} (f : V → W) (v : V)
    (z : OrderedListChain V) :
    orderedListChainMap f (orderedListCone v z) =
      orderedListCone (f v) (orderedListChainMap f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp

theorem orderedListChainMap_boundaryWord {V W : Type*} (f : V → W) (l : List V) :
    orderedListChainMap f (orderedListBoundaryWord l) =
      orderedListBoundaryWord (l.map f) := by
  induction l with
  | nil => simp [orderedListBoundaryWord]
  | cons v l ih =>
    simp only [orderedListBoundaryWord, map_sub, orderedListChainMap_single,
      orderedListChainMap_cone, ih, List.map_cons]

/-- Actual vertex maps commute with the signed integral boundary. -/
theorem orderedListChainMap_boundary {V W : Type*} (f : V → W) (z : OrderedListChain V) :
    orderedListChainMap f (orderedListBoundary V z) =
      orderedListBoundary W (orderedListChainMap f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [orderedListChainMap_boundaryWord]

end AsymptoticSierksma
