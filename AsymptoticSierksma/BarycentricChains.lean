module
public import AsymptoticSierksma.OrderedListChains
public import Mathlib.Data.List.ToFinsupp

/-! Explicit signed barycentric subdivision on augmented ordered chains.
The parameter counts vertices (so a q-simplex has parameter q+1). -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Recursively cone the subdivided boundary to the whole face barycenter.
Faces are represented by their actual vertex finite sets. -/
def barycentricChainWord {V : Type*} [DecidableEq V] : ℕ → List V → OrderedListChain (Finset V)
  | 0, _ => Finsupp.single [] 1
  | n+1, l => by
    classical
    exact orderedListCone l.toFinset
      (Finsupp.linearCombination ℤ (barycentricChainWord n) (orderedListBoundaryWord l))

def barycentricChainMap (V : Type*) [DecidableEq V] (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (Finset V) :=
  Finsupp.linearCombination ℤ (barycentricChainWord n)

@[simp] theorem barycentricChainMap_single {V : Type*} [DecidableEq V] (n : ℕ) (l : List V) (a : ℤ) :
    barycentricChainMap V n (Finsupp.single l a) = a • barycentricChainWord n l := by
  simp [barycentricChainMap]

theorem barycentricChainWord_succ {V : Type*} [DecidableEq V] (n : ℕ) (l : List V) :
    barycentricChainWord (n+1) l =
      orderedListCone l.toFinset (barycentricChainMap V n (orderedListBoundaryWord l)) := by
  classical
  rfl

theorem boundary_barycentricChainMap_zero {V : Type*} [DecidableEq V] (z : OrderedListChain V) :
    orderedListBoundary (Finset V) (barycentricChainMap V 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [barycentricChainWord, orderedListBoundaryWord]

/-- The signed recursive subdivision really commutes with the boundary.
This holds on arbitrary integral chains, before quotienting degeneracies. -/
theorem barycentricChainMap_boundary {V : Type*} [DecidableEq V] (n : ℕ) (z : OrderedListChain V) :
    orderedListBoundary (Finset V) (barycentricChainMap V (n+1) z) =
      barycentricChainMap V n (orderedListBoundary V z) := by
  induction n generalizing z with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, map_smul, barycentricChainWord_succ,
        orderedListBoundary_cone, boundary_barycentricChainMap_zero, map_zero, sub_zero,
        orderedListBoundary_single]
  | succ n ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, map_smul, barycentricChainWord_succ,
        orderedListBoundary_cone, ih, orderedListBoundaryWord_squared, map_zero,
        sub_zero, orderedListBoundary_single]

end AsymptoticSierksma
