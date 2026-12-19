module
public import AsymptoticSierksma.RelativeOrderedListCup
public import AsymptoticSierksma.SignListCochains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The actual sign factor is invariant for labels through any character. -/
theorem signTupleEdge_invariant {G V : Type*} [Group G] [MulAction G V]
    (χ : G → ZMod 2) (a : V → ZMod 2)
    (ha : ∀ g v,a (g • v)=a v+χ g) : TupleInvariant G (signTupleEdge a) := by
  intro g c
  change signEdge (a (g • c 0)) (a (g • c 1))=_
  rw [ha,ha,signEdge_translate]
  rfl

/-- Literal agreement of the degree-one factor with the geometric sign list cochain. -/
theorem signTupleEdge_list {V : Type*} (a : V → ZMod 2) :
    tupleListCochain 2 (signTupleEdge a)=listSignCochain 1 a := by
  funext l
  unfold listSignCochain
  congr 1
  funext c
  simp [signTupleEdge,signCupCoefficient]

/-- Local sign-character primitives on a whole-simplex cover assemble into
an actual invariant primitive of their ordered product. -/
theorem exists_relative_sign_product_primitive {G V : Type*}
    [Group G] [MulAction G V] [DecidableEq V] [Fintype V]
    (n : ℕ) (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (χ : Fin (n+1) → G → ZMod 2) (label : Fin (n+1) → V → ZMod 2)
    (hlabel : ∀ j g v,label j (g • v)=label j v+χ j g)
    (φ : Fin (n+1) → List V → ZMod 2)
    (hφ : ∀ j l,l.length=2 → IsOrderedComplexWord (K j) l →
      evalListCochain (φ j) (orderedListBoundaryWord l)=listSignCochain 1 (label j) l)
    (hφinv : ∀ j (g : G) l,l.length=1 → IsOrderedComplexWord (K j) l →
      φ j (l.map (fun v => g • v))=φ j l) :
    ∃ P : List V → ZMod 2,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=n+2 → IsOrderedComplexWord L l →
        evalListCochain P (orderedListBoundaryWord l)=
          uniformListCup 0 (n+1) (fun j => signTupleEdge (label j)) l := by
  have h := exists_invariant_ordered_relative_cup_primitive 0 n L K hK hcover
    (fun j => signTupleEdge (label j)) (fun j => signTupleEdge_closed (label j))
    (fun j => signTupleEdge_invariant (χ j) (label j) (hlabel j)) φ
    (by intro j l hl hKj; rw [signTupleEdge_list]; exact hφ j l hl hKj) hφinv
  simpa only [Nat.zero_add,Nat.one_mul,Nat.add_zero] using h

end AsymptoticSierksma
