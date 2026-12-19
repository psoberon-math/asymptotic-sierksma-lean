module
public import AsymptoticSierksma.RelativeListCup
@[expose] public section
noncomputable section
open scoped Pointwise BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- Primitive values are needed only on genuine ordered simplices. Extend
arbitrary local primitive data by zero on tuples with repeated vertices. -/
def normalizeTuplePrimitive {q : ℕ} (a : TupleCochain F V q) : TupleCochain F V q := by
  classical
  exact fun c => if Function.Injective c then a c else 0

/-- Consecutive AW faces of an injective tuple remain injective. -/
theorem tupleSegment_injective {q : ℕ} (c : Fin (q+1) → V) (hc : Function.Injective c)
    (s r : ℕ) (h : s+r≤q) : Function.Injective (tupleSegment c s r h) := by
  intro i j hij
  have hh := congrArg Fin.val (hc hij)
  apply Fin.ext
  simpa only [tupleSegment,Fin.val_mk,Nat.add_left_cancel_iff] using hh

/-- No normalization value enters the boundary of a genuine ordered simplex. -/
theorem normalizeTuplePrimitive_coboundary {q : ℕ} (a : TupleCochain F V q)
    (c : Fin (q+2) → V) (hc : Function.Injective c) :
    tupleCoboundary F V q (normalizeTuplePrimitive a) c=tupleCoboundary F V q a c := by
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hinj : Function.Injective (fun j => c (i.succAbove j)) := hc.comp Fin.succAbove_right_injective
  simp [normalizeTuplePrimitive,hinj]

/-- The ordered product needs a factor to vanish only on injective AW faces. -/
theorem uniformTupleCup_zero_of_injective_factor (e n : ℕ)
    (u : Fin n → TupleCochain F V (e+1)) (j : Fin n) (S : Set V)
    (hj : ∀ c,Function.Injective c → (∀ i,c i∈S) → u j c=0)
    (c : Fin ((e+1)*n+1) → V) (hci : Function.Injective c) (hc : ∀ i,c i∈S) :
    uniformTupleCup e n u c=0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [uniformTupleCup]
    cases j using Fin.cases with
    | zero =>
      apply mul_eq_zero.mpr
      exact Or.inl (hj _ (tupleSegment_injective c hci _ _ _) (fun i => hc _))
    | succ j =>
      apply mul_eq_zero.mpr
      exact Or.inr (ih (fun i => u i.succ) j hj _ (tupleSegment_injective c hci _ _ _) (fun i => hc _))

/-- Local primitive equations are required only on actual injective simplices. -/
theorem relativeOrderedTupleCup_vanishes (e n : ℕ)
    (K : Fin n → PreAbstractSimplicialComplex V)
    (u : Fin n → TupleCochain F V (e+1)) (a : Fin n → TupleCochain F V e)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+1) → V) (hci : Function.Injective c) (hcover : ∃ j,tupleCarrier c∈K j) :
    uniformTupleCup e n (fun j => relativeTupleCocycle (K j) (u j) (normalizeTuplePrimitive (a j))) c=0 := by
  classical
  obtain ⟨j,hj⟩ := hcover
  refine uniformTupleCup_zero_of_injective_factor e n _ j (tupleCarrier c : Set V)
    (fun d hdi hd => ?_) c hci (fun i => (mem_tupleCarrier c _).mpr ⟨i,rfl⟩)
  have hdK : tupleCarrier d∈K j := by
    apply ((K j).isRelLowerSet_faces hj).2 _ (tupleCarrier_nonempty d)
    intro v hv
    obtain ⟨i,rfl⟩ := (mem_tupleCarrier d v).mp hv
    exact hd i
  change u j d-tupleCoboundary F V e (extendTupleCochain (K j) (normalizeTuplePrimitive (a j))) d=0
  rw [extendTupleCochain_coboundary _ _ d hdK,normalizeTuplePrimitive_coboundary _ d hdi,
    ha j d hdi hdK,sub_self]

/-- The same explicit finite relative primitive works with only genuine
ordered-cell local data; repeated tuples are never assumed locally exact. -/
theorem relativeOrderedTupleCupPrimitive_coboundary (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,Function.Injective c → tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+e+2) → V) (hci : Function.Injective c) (hcover : ∃ j,tupleCarrier c∈K j) :
    tupleCoboundary F V ((e+1)*n+e)
      (relativeTupleCupPrimitive e n K u (fun j => normalizeTuplePrimitive (a j))) c=
      uniformTupleCup e (n+1) u
        (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  rw [relativeTupleCupPrimitive,uniformTupleCupPrimitive_coboundary e n u _ _]
  · rw [relativeOrderedTupleCup_vanishes e (n+1) K u a ha _
      (tupleSegment_injective c hci _ _ _) ?_,sub_zero]
    obtain ⟨j,hj⟩ := hcover
    exact ⟨j,tupleCarrier_restriction_mem (K j) c hj _⟩
  · intro j
    ext d
    simp [relativeTupleCocycle]
  · exact hu
  · intro j
    exact relativeTupleCocycle_closed _ _ _ (hu j)

/-- Simultaneous transport preserves injectivity, so normalized local
primitive data need be invariant only on genuine local simplices. -/
theorem normalizeTuplePrimitive_local_invariant {G : Type*} [Group G] [MulAction G V]
    {q : ℕ} (K : PreAbstractSimplicialComplex V) (a : TupleCochain F V q)
    (ha : ∀ (g : G) c,Function.Injective c → tupleCarrier c∈K → a (fun i => g • c i)=a c)
    (g : G) (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) :
    normalizeTuplePrimitive a (fun i => g • c i)=normalizeTuplePrimitive a c := by
  have hinj : Function.Injective (fun i => g • c i) ↔ Function.Injective c :=
    (MulAction.injective g).of_comp_iff c
  unfold normalizeTuplePrimitive
  by_cases hi : Function.Injective c
  · simp only [ite_eq_left hi,ite_eq_left (hinj.mpr hi)]
    exact ha g c hi hc
  · simp only [ite_eq_right hi,ite_eq_right (mt hinj.mp hi)]

end AsymptoticSierksma
