module
public import AsymptoticSierksma.CharacterComponentCover
public import AsymptoticSierksma.AffineMovingCarry
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A character of the cyclic axis is its single coefficient. -/
def affineMovingCharacterScalar (p a : ℕ) (j : CharacterIndex p 1 a) : ZMod p :=
  characterVector p 1 a j 0

@[simp] theorem affineMovingCharacterScalar_eq (p a : ℕ) (j : CharacterIndex p 1 a) :
    affineMovingCharacterScalar p a j=(j.2.2.val+1 : ℕ) := by
  have hj : j.1=(0 : Fin 1) := Subsingleton.elim _ _
  simpa only [affineMovingCharacterScalar,hj] using characterVector_lead p 1 a j

theorem affineMovingCharacterScalar_ne_zero (p a : ℕ) [Fact p.Prime]
    (ha : a<p) (j : CharacterIndex p 1 a) : affineMovingCharacterScalar p a j≠0 := by
  have hj : j.1=(0 : Fin 1) := Subsingleton.elim _ _
  simpa only [affineMovingCharacterScalar,hj] using characterVector_lead_ne_zero p 1 a ha j

/-- The actual vector character used in the geometric chart is multiplication
by this nonzero scalar on the cyclic color axis. -/
theorem vectorLinearCharacter_cyclic (p a : ℕ) (j : CharacterIndex p 1 a) (c : ZMod p) :
    vectorLinearCharacter p 1 (characterVector p 1 a j) (fun _=>c)=
      affineMovingCharacterScalar p a j*c := by
  simp [vectorLinearCharacter,affineMovingCharacterScalar]

/-- A finite repeated ordering of the moving characters has a unit product. -/
def affineMovingCharacterUnit {J : Type*} (p a M : ℕ)
    (e : Fin M ≃ J × CharacterIndex p 1 a) : ZMod p :=
  ∏j,affineMovingCharacterScalar p a (e j).2

theorem affineMovingCharacterUnit_ne_zero {J : Type*} (p a M : ℕ) [Fact p.Prime]
    (ha : a<p) (e : Fin M ≃ J × CharacterIndex p 1 a) :
    affineMovingCharacterUnit p a M e≠0 := by
  exact Finset.prod_ne_zero_iff.mpr
    (fun j _=>affineMovingCharacterScalar_ne_zero p a ha (e j).2)

/-- There are exactly `a` chosen inverse-pair characters on one cyclic axis. -/
def cyclicCharacterIndexEquiv (p a : ℕ) : CharacterIndex p 1 a ≃ Fin a where
  toFun j := j.2.2
  invFun j := ⟨0,(Fin.elim0,j)⟩
  left_inv j := by
    rcases j with ⟨i,f,j⟩
    have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hf : f=Fin.elim0 := by
      funext z
      have hz := z.isLt
      simp at hz
    subst f
    rfl
  right_inv j := rfl

theorem affineMovingCharacter_count {J : Type*} [Fintype J] (p a M : ℕ)
    [NeZero p] (e : Fin M ≃ J × CharacterIndex p 1 a) : M=Fintype.card J*a := by
  have h := Fintype.card_congr e
  simpa only [Fintype.card_fin,Fintype.card_prod,
    Fintype.card_congr (cyclicCharacterIndexEquiv p a)] using h

/-- The actual chart-to-reference primitive for any ordering of repeated
cyclic moving characters. -/
def affineMovingCharacterPrimitive {J V : Type*} (p a M : ℕ) [Fact p.Prime]
    (e : Fin M ≃ J × CharacterIndex p 1 a) (b : V → ZMod p)
    (label : Fin M → V → ZMod p) : List V → ZMod p :=
  affineMovingCarryPrimitive p M (fun j=>affineMovingCharacterScalar p a (e j).2) b label

theorem affineMovingCharacterPrimitive_coboundary {J V : Type*}
    (p a M : ℕ) [Fact p.Prime] (e : Fin M ≃ J × CharacterIndex p 1 a)
    (b : V → ZMod p) (label : Fin M → V → ZMod p) (l : List V) :
    evalListCochain (affineMovingCharacterPrimitive p a M e b label) (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (label j)) l-
        affineMovingCharacterUnit p a M e*listCarryCochain p M b l :=
  affineMovingCarryPrimitive_coboundary p M _ b label l

theorem affineMovingCharacterPrimitive_invariant {G J V : Type*}
    [Group G] [MulAction G V] (p a M : ℕ) [Fact p.Prime]
    (e : Fin M ≃ J × CharacterIndex p 1 a) (χ : G → ZMod p)
    (b : V → ZMod p) (label : Fin M → V → ZMod p)
    (hb : ∀g v,b (g • v)=b v+χ g)
    (hlabel : ∀j g v,label j (g • v)=label j v+
      vectorLinearCharacter p 1 (characterVector p 1 a (e j).2) (fun _=>χ g))
    (g : G) (l : List V) :
    affineMovingCharacterPrimitive p a M e b label (l.map (fun v=>g • v))=
      affineMovingCharacterPrimitive p a M e b label l := by
  apply affineMovingCarryPrimitive_invariant p M χ _ b label hb
  intro j g v
  simpa only [vectorLinearCharacter_cyclic] using hlabel j g v

end AsymptoticSierksma
