module
public import AsymptoticSierksma.RelativeCupProduct
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G F V : Type*} [Group G] [Field F] [MulAction G V]

/-- Ordinary invariance for the actual simultaneous action on a tuple. -/
def TupleInvariant (G : Type*) [Group G] {V F : Type*} [MulAction G V] {q : ℕ}
    (u : TupleCochain F V q) : Prop := ∀ (g : G) c,u (fun i => g • c i)=u c

theorem tupleCarrier_smul [DecidableEq V] {q : ℕ} (g : G) (c : Fin (q+1) → V) :
    tupleCarrier (fun i => g • c i)=g • tupleCarrier c := by
  simp only [tupleCarrier,Finset.smul_finset_def,Finset.image_image]
  ext v
  simp

/-- Membership of a whole local face is preserved in both directions. -/
theorem tupleCarrier_smul_mem_iff [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K) (g : G) (c : Fin (q+1) → V) :
    tupleCarrier (fun i => g • c i)∈K ↔ tupleCarrier c∈K := by
  rw [tupleCarrier_smul]
  constructor
  · intro h
    simpa using hK g⁻¹ (g • tupleCarrier c) h
  · exact hK g _

/-- A primitive need be invariant only on its own local subcomplex; extending
whole faces by zero gives a globally invariant cochain. -/
theorem extendTupleCochain_invariant [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K) (a : TupleCochain F V q)
    (ha : ∀ (g : G) c,tupleCarrier c∈K → a (fun i => g • c i)=a c) :
    TupleInvariant G (extendTupleCochain K a) := by
  intro g c
  by_cases hc : tupleCarrier c∈K
  · have hgc := (tupleCarrier_smul_mem_iff K hK g c).mpr hc
    simp only [extendTupleCochain,if_pos hc,if_pos hgc]
    exact ha g c hc
  · have hgc := mt (tupleCarrier_smul_mem_iff K hK g c).mp hc
    simp only [extendTupleCochain,if_neg hc,if_neg hgc]

/-- Actual alternating deletion preserves simultaneous invariance. -/
theorem tupleCoboundary_invariant {q : ℕ} (u : TupleCochain F V q)
    (hu : TupleInvariant G u) : TupleInvariant G (tupleCoboundary F V q u) := by
  intro g c
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg ((-1:F)^i.val * ·) (hu g (fun j => c (i.succAbove j)))

/-- Corrected relative cocycles require no separate invariance in unrelated
factors: the given simultaneous group action is enough. -/
theorem relativeTupleCocycle_invariant [DecidableEq V] {q : ℕ}
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ (g : G) s,s∈K → g • s∈K)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (hu : TupleInvariant G u)
    (ha : ∀ (g : G) c,tupleCarrier c∈K → a (fun i => g • c i)=a c) :
    TupleInvariant G (relativeTupleCocycle K u a) := by
  intro g c
  change u (fun i => g • c i)-tupleCoboundary F V q (extendTupleCochain K a) (fun i => g • c i)=_
  rw [hu,tupleCoboundary_invariant _ (extendTupleCochain_invariant K hK a ha)]
  rfl

/-- Finite ordered products preserve the actual simultaneous invariance. -/
theorem uniformTupleCup_invariant (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ i,TupleInvariant G (u i)) : TupleInvariant G (uniformTupleCup e n u) := by
  intro g c
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCup]
    exact congrArg₂ (·*·)
      (hu 0 g (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)))
      (ih (fun i => u i.succ) (fun i => hu i.succ)
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega)))

/-- The explicit finite transgression itself is invariant. -/
theorem uniformTupleCupPrimitive_invariant (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ i,TupleInvariant G (u i)) (hv : ∀ i,TupleInvariant G (v i))
    (ha : ∀ i,TupleInvariant G (a i)) : TupleInvariant G (uniformTupleCupPrimitive e n u v a) := by
  intro g c
  induction n with
  | zero => exact ha 0 g (tupleSegment c 0 e (by simp))
  | succ n ih =>
    simp only [uniformTupleCupPrimitive]
    apply congrArg₂ (·+·)
    · exact congrArg₂ (·*·)
        (ha 0 g (tupleSegment c 0 e (by simp only [Nat.mul_succ]; omega)))
        (uniformTupleCup_invariant e (n+1) (fun i => u i.succ) (fun i => hu i.succ) g
          (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)))
    · apply congrArg₂ (·*·)
      · exact congrArg ((-1:F)^(e+1)*·)
          (hv 0 g (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)))
      · exact ih (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ)
          (fun i => hu i.succ) (fun i => hv i.succ) (fun i => ha i.succ)
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ]; omega))

/-- The finite relative primitive descends to the actual group orbit
cochains; each local primitive is tested only on its own subcomplex. -/
theorem relativeTupleCupPrimitive_invariant [DecidableEq V] (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (hK : ∀ j (g : G) s,s∈K j → g • s∈K j)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,TupleInvariant G (u j))
    (ha : ∀ j (g : G) c,tupleCarrier c∈K j → a j (fun i => g • c i)=a j c) :
    TupleInvariant G (relativeTupleCupPrimitive e n K u a) :=
  uniformTupleCupPrimitive_invariant e n u _ _ hu
    (fun j => relativeTupleCocycle_invariant (K j) (hK j) (u j) (a j) (hu j) (ha j))
    (fun j => extendTupleCochain_invariant (K j) (hK j) (a j) (ha j))

end AsymptoticSierksma
