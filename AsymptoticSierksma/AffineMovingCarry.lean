module
public import AsymptoticSierksma.CarryTupleFactors
public import AsymptoticSierksma.CarryLinearity
public import AsymptoticSierksma.UniformListCupNaturality
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The explicit least-lift scalar correction on one edge. -/
def carryTupleScaleCorrection {V : Type*} (p : ℕ) (t : ZMod p) (b : V → ZMod p) :
    TupleCochain (ZMod p) V 1 := fun c=>liftScaleCorrection p t (b (c 0)-b (c 1))

theorem carryTupleScaleCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (t : ZMod p) (b : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleScaleCorrection p t b)=
      carryTupleFactor p (fun v=>t*b v)-t • carryTupleFactor p b := by
  funext c
  have h := carry_scale_coboundary p t (b (c 0)) (b (c 1)) (b (c 2))
  convert h using 1 <;>
    norm_num [tupleCoboundary,carryTupleScaleCorrection,carryTupleFactor,
      Fin.sum_univ_succ,Fin.succAbove,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Varying a character-equivariant label and scaling its basic character both
have explicit corrections; this is their sum on actual edges. -/
def carryTupleCharacterCorrection {V : Type*} (p : ℕ) (t : ZMod p)
    (b a : V → ZMod p) : TupleCochain (ZMod p) V 1 :=
  carryTupleCorrection p (fun v=>t*b v) a + carryTupleScaleCorrection p t b

theorem carryTupleCharacterCorrection_coboundary {V : Type*} (p : ℕ) [Fact p.Prime]
    (t : ZMod p) (b a : V → ZMod p) :
    tupleCoboundary (ZMod p) V 1 (carryTupleCharacterCorrection p t b a)=
      carryTupleFactor p a-t • carryTupleFactor p b := by
  rw [carryTupleCharacterCorrection,map_add,carryTupleCorrection_coboundary,
    carryTupleScaleCorrection_coboundary]
  abel

/-- The scalar correction is invariant under any common color translation. -/
theorem carryTupleScaleCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (t : ZMod p) (b : V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g) : TupleInvariant G (carryTupleScaleCorrection p t b) := by
  intro g c
  change liftScaleCorrection p t (b (g • c 0)-b (g • c 1))=_
  rw [hb,hb,add_sub_add_right_eq_sub]
  rfl

theorem carryTupleCharacterCorrection_invariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) (χ : G → ZMod p) (t : ZMod p) (b a : V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g) (ha : ∀g v,a (g • v)=a v+t*χ g) :
    TupleInvariant G (carryTupleCharacterCorrection p t b a) := by
  intro g c
  change carryTupleCorrection p (fun v=>t*b v) a (fun i=>g • c i)+
      carryTupleScaleCorrection p t b (fun i=>g • c i)=_
  rw [carryTupleCorrection_invariant p (fun g=>t*χ g) _ a
      (by intro g v;rw [hb,mul_add]) ha g c,
    carryTupleScaleCorrection_invariant p χ t b hb g c]
  rfl

/-- Ordered AW multiplication is multilinear in its entire finite factor family. -/
theorem uniformTupleCup_scalars {F V : Type*} [Field F] (e n : ℕ)
    (t : Fin n → F) (u : Fin n → TupleCochain F V (e+1))
    (c : Fin ((e+1)*n+1) → V) :
    uniformTupleCup e n (fun j=>t j • u j) c=
      (∏j,t j)*uniformTupleCup e n u c := by
  induction n with
  | zero => simp [uniformTupleCup]
  | succ n ih =>
    simp only [uniformTupleCup,Pi.smul_apply,smul_eq_mul,ih,Fin.prod_univ_succ]
    ring

/-- A constant family of actual degree-two carries is precisely the raw
winding cup coefficient, with the manuscript's consecutive triples. -/
theorem uniformTupleCup_carry {V : Type*} (p n : ℕ) [Fact p.Prime]
    (b : V → ZMod p) (c : Fin (2*n+1) → V) :
    uniformTupleCup 1 n (fun _=>carryTupleFactor p b) c=
      carryCupCoefficient p n (fun i=>b (c i)) := by
  induction n with
  | zero => simp [uniformTupleCup,carryCupCoefficient]
  | succ n ih =>
    rw [uniformTupleCup,ih]
    unfold carryCupCoefficient
    rw [Fin.prod_univ_succ]
    simp only [carryTupleFactor]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1 <;> apply congrArg b <;> apply congrArg c <;> apply Fin.ext <;>
      simp <;> omega

/-- Scalars pull out of the actual homogeneous list cup as their product. -/
theorem uniformListCup_scaled_carry {V : Type*} (p n : ℕ) [Fact p.Prime]
    (t : Fin n → ZMod p) (b : V → ZMod p) (l : List V) :
    uniformListCup 1 n (fun j=>t j • carryTupleFactor p b) l=
      (∏j,t j)*listCarryCochain p n b l := by
  unfold uniformListCup listCarryCochain tupleListCochain
  split_ifs with h
  · rw [uniformTupleCup_scalars,uniformTupleCup_carry]
  · simp

/-- The actual finite moving-character transgression.  The zero-factor case
has the zero primitive; positive families use the explicit AW telescope. -/
def affineMovingCarryPrimitive {V : Type*} (p : ℕ) [Fact p.Prime] : (M : ℕ) →
    (Fin M → ZMod p) → (V → ZMod p) → (Fin M → V → ZMod p) → List V → ZMod p
  | 0, _, _, _ => fun _=>0
  | n+1, t, b, a => uniformListCupPrimitive 1 n
      (fun j=>carryTupleFactor p (a j)) (fun j=>t j • carryTupleFactor p b)
      (fun j=>carryTupleCharacterCorrection p (t j) b (a j))

/-- Every actual moving chart cup differs from the raw cyclic winding cup
by a genuine coboundary, with scalar the product of its character scalars. -/
theorem affineMovingCarryPrimitive_coboundary {V : Type*} (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (b : V → ZMod p) (a : Fin M → V → ZMod p) (l : List V) :
    evalListCochain (affineMovingCarryPrimitive p M t b a) (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (a j)) l-
        (∏j,t j)*listCarryCochain p M b l := by
  cases M with
  | zero =>
    simp [affineMovingCarryPrimitive,uniformListCup,listCarryCochain,
      tupleListCochain,uniformTupleCup,carryCupCoefficient,evalListCochain,
      Finsupp.linearCombination_apply]
  | succ n =>
    rw [affineMovingCarryPrimitive,
      uniformListCupPrimitive_coboundary_all 1 n _ _ _
        (fun j=>carryTupleCharacterCorrection_coboundary p (t j) b (a j))
        (fun j=>carryTupleFactor_closed p (a j))
        (fun j=>by rw [map_smul,carryTupleFactor_closed,smul_zero]),
      uniformListCup_scaled_carry]

/-- The same comparison as a linear-map identity on all integral list chains. -/
theorem affineMovingCarryPrimitive_comp_boundary {V : Type*} (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (b : V → ZMod p) (a : Fin M → V → ZMod p) :
    (evalListCochain (affineMovingCarryPrimitive p M t b a)).comp (orderedListBoundary V)=
      evalListCochain (uniformListCup 1 M (fun j=>carryTupleFactor p (a j)))-
        evalListCochain (fun l=>(∏j,t j)*listCarryCochain p M b l) := by
  ext l
  simp [Finsupp.lsingle_apply,affineMovingCarryPrimitive_coboundary]

/-- The transgression is invariant on all ordered lists under the same
cyclic action as the actual labels. -/
theorem affineMovingCarryPrimitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (p M : ℕ) [Fact p.Prime] (χ : G → ZMod p) (t : Fin M → ZMod p)
    (b : V → ZMod p) (a : Fin M → V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g)
    (ha : ∀j g v,a j (g • v)=a j v+t j*χ g) (g : G) (l : List V) :
    affineMovingCarryPrimitive p M t b a (l.map (fun v=>g • v))=
      affineMovingCarryPrimitive p M t b a l := by
  cases M with
  | zero => rfl
  | succ n =>
    simp only [affineMovingCarryPrimitive]
    apply uniformListCupPrimitive_invariant 1 n
    · intro j
      exact carryTupleFactor_invariant p (fun g=>t j*χ g) (a j) (ha j)
    · intro j g c
      change t j*carryTupleFactor p b (fun i=>g • c i)=_
      rw [carryTupleFactor_invariant p χ b hb g c]
      rfl
    · intro j
      exact carryTupleCharacterCorrection_invariant p χ (t j) b (a j) hb (ha j)

/-- Nonzero characters give a nonzero coefficient of the raw winding cup. -/
theorem affineMovingCarry_scalar_ne_zero (p M : ℕ) [Fact p.Prime]
    (t : Fin M → ZMod p) (ht : ∀j,t j≠0) : (∏j,t j)≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>ht j)

end AsymptoticSierksma
