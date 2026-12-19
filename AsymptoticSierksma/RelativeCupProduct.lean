module
public import AsymptoticSierksma.UniformTupleCup
public import AsymptoticSierksma.BarycentricRefinement
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The actual finite vertex carrier of an ordered tuple. -/
def tupleCarrier {q : ℕ} (c : Fin (q+1) → V) : Finset V := by
  classical
  exact Finset.univ.image c

@[simp] theorem mem_tupleCarrier {q : ℕ} (c : Fin (q+1) → V) (v : V) :
    v∈tupleCarrier c ↔ ∃ i,c i=v := by
  classical
  simp [tupleCarrier]

theorem tupleCarrier_nonempty {q : ℕ} (c : Fin (q+1) → V) : (tupleCarrier c).Nonempty :=
  ⟨c 0,(mem_tupleCarrier c _).mpr ⟨0,rfl⟩⟩

theorem tupleCarrier_comp_subset {q r : ℕ} (c : Fin (q+1) → V) (f : Fin (r+1) → Fin (q+1)) :
    tupleCarrier (c ∘ f) ⊆ tupleCarrier c := by
  intro v hv
  obtain ⟨i,rfl⟩ := (mem_tupleCarrier _ _).mp hv
  exact (mem_tupleCarrier _ _).mpr ⟨f i,rfl⟩

theorem tupleCarrier_restriction_mem {q r : ℕ} (K : PreAbstractSimplicialComplex V)
    (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) (f : Fin (r+1) → Fin (q+1)) :
    tupleCarrier (c ∘ f)∈K :=
  (K.isRelLowerSet_faces hc).2 (tupleCarrier_comp_subset c f) (tupleCarrier_nonempty _)

/-- Extension by zero uses membership of the entire face, not just vertices. -/
def extendTupleCochain {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) : TupleCochain F V q := by
  classical
  exact fun c => if tupleCarrier c∈K then a c else 0

/-- Extension agrees with the original primitive on every local face. -/
theorem extendTupleCochain_apply {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) (c : Fin (q+1) → V) (hc : tupleCarrier c∈K) :
    extendTupleCochain K a c=a c := by simp [extendTupleCochain,hc]

/-- The boundary of the zero extension agrees on the whole local subcomplex. -/
theorem extendTupleCochain_coboundary {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V q) (c : Fin (q+2) → V) (hc : tupleCarrier c∈K) :
    tupleCoboundary F V q (extendTupleCochain K a) c=tupleCoboundary F V q a c := by
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg ((-1:F)^i.val * ·)
    (extendTupleCochain_apply K a _ (tupleCarrier_restriction_mem K c hc i.succAbove))

/-- Subtracting the extended local boundary makes an actual cocycle vanish
on its local subcomplex. -/
def relativeTupleCocycle {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q) : TupleCochain F V (q+1) :=
  u-tupleCoboundary F V q (extendTupleCochain K a)

theorem relativeTupleCocycle_closed {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (hu : tupleCoboundary F V (q+1) u=0) :
    tupleCoboundary F V (q+1) (relativeTupleCocycle K u a)=0 := by
  rw [relativeTupleCocycle,map_sub,hu,tupleCoboundary_squared,sub_zero]

theorem relativeTupleCocycle_vanishes {q : ℕ} (K : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (q+1)) (a : TupleCochain F V q)
    (ha : ∀ c, tupleCarrier c∈K → tupleCoboundary F V q a c=u c)
    (c : Fin (q+2) → V) (hc : tupleCarrier c∈K) :
    relativeTupleCocycle K u a c=0 := by
  change u c-tupleCoboundary F V q (extendTupleCochain K a) c=0
  rw [extendTupleCochain_coboundary K a c hc,ha c hc,sub_self]

/-- Any zero cup factor forces the ordered family product to vanish, provided
all of its vertex restrictions stay inside the chosen carrier. -/
theorem uniformTupleCup_zero_of_factor (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (j : Fin n) (S : Set V)
    (hj : ∀ c, (∀ i,c i∈S) → u j c=0)
    (c : Fin ((e+1)*n+1) → V) (hc : ∀ i,c i∈S) : uniformTupleCup e n u c=0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [uniformTupleCup]
    cases j using Fin.cases with
    | zero =>
      apply mul_eq_zero.mpr
      exact Or.inl (hj (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega)) (fun i => hc _))
    | succ j =>
      apply mul_eq_zero.mpr
      exact Or.inr (ih (fun i => u i.succ) j hj
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega)) (fun i => hc _))

/-- A cover by whole simplices annihilates the actual product of the
corrected cocycles: its j-th AW face stays in the j-th covering subcomplex. -/
theorem relativeTupleCup_vanishes (e n : ℕ)
    (K : Fin n → PreAbstractSimplicialComplex V)
    (u : Fin n → TupleCochain F V (e+1)) (a : Fin n → TupleCochain F V e)
    (ha : ∀ j c, tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+1) → V) (hcover : ∃ j,tupleCarrier c∈K j) :
    uniformTupleCup e n (fun j => relativeTupleCocycle (K j) (u j) (a j)) c=0 := by
  classical
  obtain ⟨j,hj⟩ := hcover
  refine uniformTupleCup_zero_of_factor e n _ j (tupleCarrier c : Set V)
    (fun d hd => ?_) c (fun i => (mem_tupleCarrier c _).mpr ⟨i,rfl⟩)
  apply relativeTupleCocycle_vanishes (K j) (u j) (a j) (ha j) d
  apply ((K j).isRelLowerSet_faces hj).2 _ (tupleCarrier_nonempty d)
  intro v hv
  obtain ⟨i,rfl⟩ := (mem_tupleCarrier d v).mp hv
  exact hd i

/-- Explicit finite relative cup-product primitive. Local primitives are
extended by zero and then inserted into the certified finite transgression. -/
def relativeTupleCupPrimitive (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e) :
    TupleCochain F V ((e+1)*n+e) :=
  uniformTupleCupPrimitive e n u (fun j => relativeTupleCocycle (K j) (u j) (a j))
    (fun j => extendTupleCochain (K j) (a j))

/-- The ordered product is a genuine coboundary on every simplex covered
by a local-character zero-free subcomplex. No other-factor invariance,
commutativity in cohomology, or Euler-class premise is used. -/
theorem relativeTupleCupPrimitive_coboundary (e n : ℕ)
    (K : Fin (n+1) → PreAbstractSimplicialComplex V)
    (u : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (hu : ∀ j,tupleCoboundary F V (e+1) (u j)=0)
    (ha : ∀ j c,tupleCarrier c∈K j → tupleCoboundary F V e (a j) c=u j c)
    (c : Fin ((e+1)*n+e+2) → V) (hcover : ∃ j,tupleCarrier c∈K j) :
    tupleCoboundary F V ((e+1)*n+e) (relativeTupleCupPrimitive e n K u a) c=
      uniformTupleCup e (n+1) u
        (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  rw [relativeTupleCupPrimitive,uniformTupleCupPrimitive_coboundary e n u _ _]
  · rw [relativeTupleCup_vanishes e (n+1) K u a ha _ ?_,sub_zero]
    obtain ⟨j,hj⟩ := hcover
    exact ⟨j,tupleCarrier_restriction_mem (K j) c hj _⟩
  · intro j
    ext d
    simp [relativeTupleCocycle]
  · exact hu
  · intro j
    exact relativeTupleCocycle_closed (K j) (u j) (a j) (hu j)

end AsymptoticSierksma
