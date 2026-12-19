module
public import AsymptoticSierksma.TupleCarryCochains
public import AsymptoticSierksma.OrderedListBoundaryFormula
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Extend a homogeneous tuple cochain to actual lists by zero in other lengths. -/
def tupleListCochain {V F : Type*} [Zero F] (n : ℕ) (φ : (Fin n → V) → F) (l : List V) : F :=
  if h : l.length=n then φ (fun i => l.get ⟨i.val,by omega⟩) else 0

@[simp]
theorem tupleListCochain_ofFn {V F : Type*} [Zero F] (n : ℕ)
    (φ : (Fin n → V) → F) (w : Fin n → V) :
    tupleListCochain n φ (List.ofFn w) = φ w := by
  simp [tupleListCochain]

/-- The actual carry cup cochain on arbitrary ordered vertex lists. -/
def listCarryCochain {V : Type*} (p k : ℕ) (label : V → ZMod p) : List V → ZMod p :=
  tupleListCochain (2*k+1) (fun w => carryCupCoefficient p k (fun i => label (w i)))

/-- The explicit least-lift/AW correction on arbitrary ordered vertex lists. -/
def listCarryPrimitive {V : Type*} (p k : ℕ) (a b : V → ZMod p) : List V → ZMod p :=
  tupleListCochain (2*k+2) (fun w => carryPowerCorrection p k
    (fun i => a (w i)) (fun i => b (w i)))

/-- Integer-chain evaluation of a scalar cochain. -/
def evalListCochain {V F : Type*} [AddCommGroup F] (φ : List V → F) : OrderedListChain V →ₗ[ℤ] F :=
  Finsupp.linearCombination ℤ φ

/-- The actual signed integral boundary pairs to zero with the carry cup
cochain on every vertex tuple, including all degenerate ones. -/
theorem listCarryCochain_cocycle_ofFn {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (w : Fin (2*k+2) → V) :
    evalListCochain (listCarryCochain p k label)
      (orderedListBoundaryWord (List.ofFn w)) = 0 := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listCarryCochain,tupleListCochain_ofFn]
  exact carryCupCoefficient_cocycle p k (fun i => label (w i))

/-- Naturality is a genuine list-cochain coboundary equality, evaluated
against the actual integral alternating boundary, with an explicit primitive. -/
theorem listCarryPrimitive_coboundary_ofFn {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (w : Fin (2*k+3) → V) :
    evalListCochain (listCarryPrimitive p k a b)
      (orderedListBoundaryWord (List.ofFn w)) =
    listCarryCochain p (k+1) b (List.ofFn w) - listCarryCochain p (k+1) a (List.ofFn w) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listCarryPrimitive,tupleListCochain_ofFn,listCarryCochain]
  convert carryPowerCorrection_coboundary p k (fun i => a (w i)) (fun i => b (w i)) using 1

/-- Homogeneous arbitrary lists can be recovered from their actual entries. -/
theorem exists_ofFn_of_length {V : Type*} {n : ℕ} (l : List V) (hl : l.length=n) :
    ∃ w : Fin n → V, List.ofFn w=l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

/-- Carry closure for arbitrary lists of the relevant degree; repeated
vertices and arbitrary order are allowed. -/
theorem listCarryCochain_cocycle {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (l : List V) (hl : l.length=2*k+2) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundaryWord l) = 0 := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listCarryCochain_cocycle_ofFn p k label w

/-- Explicit carry naturality for arbitrary lists of the relevant degree. -/
theorem listCarryPrimitive_coboundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (l : List V) (hl : l.length=2*k+3) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundaryWord l) =
      listCarryCochain p (k+1) b l - listCarryCochain p (k+1) a l := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listCarryPrimitive_coboundary_ofFn p k a b w

end AsymptoticSierksma
