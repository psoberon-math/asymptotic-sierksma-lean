module
public import AsymptoticSierksma.BinaryReferenceCount
public import AsymptoticSierksma.SignTupleFactors
public import AsymptoticSierksma.OrderedJoinListBridge
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

abbrev BinaryCharacterFactor (k d : ℕ) := Fin (d+1)×CharacterIndex 2 k 1
abbrev binaryCharacterLength (k d : ℕ) := Fintype.card (BinaryCharacterFactor k d)

def binaryCanonicalOrder (k d : ℕ) : BinaryCharacterOrder (binaryCharacterLength k d) k d :=
  (Fintype.equivFin (BinaryCharacterFactor k d)).symm

def binaryOrderedCharacterVector (k d : ℕ) (a : Fin (binaryCharacterLength k d)) : Fin k→ZMod 2 :=
  binaryCharacterCoefficients (binaryCharacterLength k d) k d (binaryCanonicalOrder k d) a

abbrev binaryReferenceDimension (k d : ℕ) := ∑i,manuscriptDegrees 2 k d i

def binaryCanonicalReference (k d : ℕ) :
    OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2) (binaryReferenceDimension k d) (binaryReferenceDimension k d) :=
  binaryCharacterReference (binaryCharacterLength k d) k d (binaryCanonicalOrder k d)

theorem binaryReferenceTotalDegree (k d : ℕ) :
    binaryReferenceDimension k d=(2^k-1)*(d+1) := sum_manuscriptDegrees 2 k d (by omega)

theorem binaryCharacterLength_pos (k d : ℕ) (hk : 0<k) : 0<binaryCharacterLength k d := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨(0,⟨⟨0,hk⟩,(Fin.elim0,0)⟩)⟩

/-- The chosen character order matches precisely the mass and coordinate
blocks in the geometric target, without changing its character vectors. -/
def binaryCharacterOptionOrder (k d : ℕ) :
    Fin (binaryCharacterLength k d)≃Option (Fin d)×CharacterIndex 2 k 1 :=
  (binaryCanonicalOrder k d).trans (Equiv.prodCongr (finSuccEquiv d) (Equiv.refl _))

theorem binaryCharacterOptionOrder_vector (k d : ℕ) (a : Fin (binaryCharacterLength k d)) :
    characterVector 2 k 1 ((binaryCharacterOptionOrder k d) a).2 =
      binaryOrderedCharacterVector k d a := rfl

/-- The actual ordered character sign product is the geometric list cup family. -/
theorem coordinateSignCochain_list {I : Type*} [Fintype I] [LinearOrder I]
    (M N : ℕ) (c : Fin M→I→ZMod 2) (σ : OrderedJoinFace N M (I→ZMod 2)) :
    coordinateSignCochain M N c σ =
      uniformListCup 0 M (fun a=>signTupleEdge
        (fun v : Fin (N+1)×(I→ZMod 2)=>∑i,c a i*v.2 i)) σ.vertexWord := by
  unfold uniformListCup OrderedJoinFace.vertexWord
  rw [List.ofFn_congr (by omega : M+1=(0+1)*M+1),tupleListCochain_ofFn,
    uniformTupleCup_eq_prod]
  change coordinateSignProduct M c σ.colors = _
  rw [coordinateSignProduct_character]
  apply Finset.prod_congr rfl
  intro a ha
  simp only [signTupleEdge,tupleSegment]
  congr 2 <;> funext i <;> congr 1 <;>
    apply congrArg (fun t=>σ.colors t i) <;> apply Fin.ext <;> simp

/-- The canonical reference used by counting is exactly the ordered list
product used by the local sign-character primitive construction. -/
theorem binaryCanonicalReference_list (k d : ℕ)
    (σ : OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d) (Fin k→ZMod 2)) :
    binaryCanonicalReference k d σ =
      uniformListCup 0 (binaryCharacterLength k d)
        (fun a=>signTupleEdge (fun v : Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2)=>
          ∑i,binaryOrderedCharacterVector k d a i*v.2 i)) σ.vertexWord := by
  unfold binaryCanonicalReference binaryCharacterReference
  rw [cochainDegreeEquiv_apply,coordinateSignCochain_list]
  congr 1
  have h (N q r : ℕ) (hqr:q=r) (τ:OrderedJoinFace N q (Fin k→ZMod 2)) :
      (τ.castDegree hqr).vertexWord=τ.vertexWord := by subst r;rfl
  exact h _ _ _ _ _

end AsymptoticSierksma
