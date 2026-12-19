module

public import AsymptoticSierksma.OddPrimePowerCountFromPrimitive
public import AsymptoticSierksma.CarryTupleFactors

/-! Exact comparison of the original character reference with the finite
list-cochain cup family used by the geometric relative-primitive argument. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The actual ordered cup family is the same tuple family on its position-color vertices. -/
theorem uniformCupFamily_vertexCarry_apply (p N M : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] (χ : Fin M → H →+ ZMod p)
    (a : (j : Fin M) → EquivariantVertexLabel p N H (χ j))
    (σ : OrderedJoinFace N (2*M) H) :
    uniformCupFamily (ZMod p) H N 1 M (fun j => vertexCarryCochain p N H (χ j) (a j)) σ =
      uniformTupleCup 1 M (fun j => carryTupleFactor p (fun v : Fin (N+1) × H =>
        (a j).val v.1 v.2)) (fun i => (σ.positions i,σ.colors i)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree,ih,uniformTupleCup]
    rfl

/-- Tuple and list descriptions agree on every actual ordered face. -/
theorem characterCarryFamily_list (p N M : ℕ) [Fact p.Prime]
    {I : Type*} [Fintype I] (c : Fin M → I → ZMod p)
    (σ : OrderedJoinFace N (2*M) (I → ZMod p)) :
    characterCarryFamily p N M c σ =
      uniformListCup 1 M (fun j => carryTupleFactor p
        (fun v : Fin (N+1) × (I → ZMod p) => carryCharacter p (c j) v.2)) σ.vertexWord := by
  unfold uniformListCup OrderedJoinFace.vertexWord
  rw [tupleListCochain_ofFn]
  exact uniformCupFamily_vertexCarry_apply p N M (I → ZMod p)
    (fun j => carryCharacter p (c j)) (fun j => characterVertexLabel p N (c j)) σ

/-- A displayed dimension transport leaves the actual vertex list unchanged. -/
theorem OrderedJoinFace.vertexWord_castDegree {N q r : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (h : q=r) : (σ.castDegree h).vertexWord=σ.vertexWord := by
  subst r
  rfl

/-- The exact canonical repeated inverse-pair reference used in the count
is the same list cup family whose local geometric primitives are assembled. -/
theorem oddCharacterReference_list (p m d : ℕ) [Fact p.Prime]
    (σ : OrderedJoinFace (oddReferenceDimension p m d) (oddReferenceDimension p m d)
      (Fin m → ZMod p)) :
    oddCharacterReference p m d σ =
      uniformListCup 1 (oddCharacterLength p m d)
        (fun j => carryTupleFactor p
          (fun v : Fin (oddReferenceDimension p m d+1) × (Fin m → ZMod p) =>
            carryCharacter p (oddOrderedCharacterVector p m d j) v.2)) σ.vertexWord := by
  unfold oddCharacterReference topCharacterReference
  rw [cochainDegreeEquiv_apply,characterCarryFamily_list,OrderedJoinFace.vertexWord_castDegree]

/-- Transport only the displayed half-range in a character index. -/
def characterIndexRangeEquiv (p m : ℕ) {a b : ℕ} (h : a=b) :
    CharacterIndex p m a ≃ CharacterIndex p m b :=
  Equiv.cast (congrArg (CharacterIndex p m) h)

@[simp]
theorem characterVector_rangeEquiv (p m : ℕ) {a b : ℕ} (h : a=b)
    (u : CharacterIndex p m a) :
    characterVector p m b (characterIndexRangeEquiv p m h u)=characterVector p m a u := by
  subst b
  rfl

/-- The d+1 repeated summands are the test map's mass block and d coordinate
blocks. This equivalence retains exactly the same selected character. -/
def oddCharacterFactorOptionEquiv (a m d : ℕ) :
    OddCharacterFactor (2*a+1) m d ≃ Option (Fin d) × CharacterIndex (2*a+1) m a :=
  Equiv.prodCongr (finSuccEquiv d) (characterIndexRangeEquiv (2*a+1) m (by omega))

/-- The fixed ordered reference can be matched directly to the Fourier
cover's Option(Fin d) repeated-block index. -/
def oddCharacterOptionOrder (a m d : ℕ) [Fact (2*a+1).Prime] :
    Fin (oddCharacterLength (2*a+1) m d) ≃
      Option (Fin d) × CharacterIndex (2*a+1) m a :=
  (oddCharacterOrder (2*a+1) m d).trans (oddCharacterFactorOptionEquiv a m d)

theorem oddCharacterOptionOrder_vector (a m d : ℕ) [Fact (2*a+1).Prime]
    (j : Fin (oddCharacterLength (2*a+1) m d)) :
    characterVector (2*a+1) m a ((oddCharacterOptionOrder a m d) j).2 =
      oddOrderedCharacterVector (2*a+1) m d j := by
  exact characterVector_rangeEquiv (2*a+1) m (by omega)
    ((oddCharacterOrder (2*a+1) m d) j).2

end AsymptoticSierksma
