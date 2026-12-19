module
public import AsymptoticSierksma.RelativeOrderedListCup
public import AsymptoticSierksma.CarryNaturality
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The precise least-residue carry factor on arbitrary labeled vertices. -/
def carryTupleFactor {V : Type*} (p : ℕ) (a : V → ZMod p) : TupleCochain (ZMod p) V 2 :=
  fun c => carry p (a (c 0)) (a (c 1)) (a (c 2))

/-- Its actual least-lift naturality correction on an edge. -/
def carryTupleCorrection {V : Type*} (p : ℕ) (a b : V → ZMod p) : TupleCochain (ZMod p) V 1 :=
  fun c => carryCorrection p (a (c 0)) (a (c 1)) (b (c 0)) (b (c 1))

theorem carryTupleFactor_closed {V : Type*} (p : ℕ) [Fact p.Prime] (a : V → ZMod p) :
    tupleCoboundary (ZMod p) V 2 (carryTupleFactor p a)=0 := by
  funext c
  have h := carry_cocycle p (a (c 0)) (a (c 1)) (a (c 2)) (a (c 3))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleFactor,Fin.sum_univ_succ,Fin.succAbove] <;> ring

theorem carryTupleCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleCorrection p a b)=carryTupleFactor p b-carryTupleFactor p a := by
  funext c
  have h := carryCorrection_coboundary p (a (c 0)) (a (c 1)) (a (c 2))
    (b (c 0)) (b (c 1)) (b (c 2))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleFactor,carryTupleCorrection,Fin.sum_univ_succ,Fin.succAbove] <;> ring

/-- A character-equivariant label gives the required simultaneous invariance;
no assumptions about the action of other character coordinates are needed. -/
theorem carryTupleFactor_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (a : V → ZMod p)
    (ha : ∀ g v,a (g • v)=a v+χ g) : TupleInvariant G (carryTupleFactor p a) := by
  intro g c
  exact (show carry p (a (g • c 0)) (a (g • c 1)) (a (g • c 2))=_ by
    rw [ha,ha,ha,carry_translate]
    rfl)

/-- The least-lift correction is invariant under the same character. -/
theorem carryTupleCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v,a (g • v)=a v+χ g) (hb : ∀ g v,b (g • v)=b v+χ g) :
    TupleInvariant G (carryTupleCorrection p a b) := by
  intro g c
  change carryCorrection p (a (g • c 0)) (a (g • c 1)) (b (g • c 0)) (b (g • c 1))=_
  rw [ha,ha,hb,hb,carryCorrection_translate]
  rfl

/-- Degree-two list factors match the already certified geometric carry
cochain exactly, rather than merely representing the same class. -/
theorem carryTupleFactor_list {V : Type*} (p : ℕ) (a : V → ZMod p) :
    tupleListCochain 3 (carryTupleFactor p a)=listCarryCochain p 1 a := by
  funext l
  unfold listCarryCochain
  congr 1
  funext c
  simp [carryTupleFactor,carryCupCoefficient,Fin.prod_univ_succ]

/-- Actual local-character carry primitives assemble into a primitive for
 their ordered product on the whole covered complex. The only local
 geometric input is each single-character primitive on its own subcomplex. -/
theorem exists_relative_carry_product_primitive {G V : Type*}
    [Group G] [MulAction G V] [DecidableEq V] [Fintype V]
    (p n : ℕ) [Fact p.Prime] (L : PreAbstractSimplicialComplex V)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (hcover : ∀ s∈L,∃ j,s∈K j)
    (χ : Fin (n+1) → G → ZMod p) (label : Fin (n+1) → V → ZMod p)
    (hlabel : ∀ j g v,label j (g • v)=label j v+χ j g)
    (φ : Fin (n+1) → List V → ZMod p)
    (hφ : ∀ j l,l.length=3 → IsOrderedComplexWord (K j) l →
      evalListCochain (φ j) (orderedListBoundaryWord l)=listCarryCochain p 1 (label j) l)
    (hφinv : ∀ j (g : G) l,l.length=2 → IsOrderedComplexWord (K j) l →
      φ j (l.map (fun v => g • v))=φ j l) :
    ∃ P : List V → ZMod p,
      (∀ (g : G) l,P (l.map (fun v => g • v))=P l) ∧
      ∀ l,l.length=2*n+3 → IsOrderedComplexWord L l →
        evalListCochain P (orderedListBoundaryWord l)=
          uniformListCup 1 (n+1) (fun j => carryTupleFactor p (label j)) l := by
  apply exists_invariant_ordered_relative_cup_primitive 1 n L K hK hcover
    (fun j => carryTupleFactor p (label j)) (fun j => carryTupleFactor_closed p (label j))
    (fun j => carryTupleFactor_invariant p (χ j) (label j) (hlabel j)) φ _ hφinv
  intro j l hl hKj
  rw [carryTupleFactor_list]
  exact hφ j l hl hKj

end AsymptoticSierksma
