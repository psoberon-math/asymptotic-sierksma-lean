module
public import AsymptoticSierksma.BinaryStaircaseReference
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Multiplicity is unchanged by an actual bijection of the factor index set. -/
theorem choiceMultiplicity_equiv_binary {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (e : A≃B) (f : B→C) (c:C) :
    choiceMultiplicity (fun a=>f (e a)) c=choiceMultiplicity f c := by
  classical
  unfold choiceMultiplicity
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))

/-- An ordered enumeration of the actual binary characters, each repeated
once for every target coordinate and the extra affine coordinate. -/
abbrev BinaryCharacterOrder (M k d : ℕ) := Fin M≃(Fin (d+1)×CharacterIndex 2 k 1)

def binaryCharacterLead (M k d : ℕ) (e : BinaryCharacterOrder M k d) (a : Fin M) : Fin k :=
  (e a).2.1

def binaryCharacterCoefficients (M k d : ℕ) (e : BinaryCharacterOrder M k d)
    (a : Fin M) : Fin k→ZMod 2 := characterVector 2 k 1 (e a).2

/-- The prescribed factor dimensions are proved from the actual character
fibers, independently of the ordering of the character family. -/
theorem binaryCharacter_multiplicities (M k d : ℕ) (e : BinaryCharacterOrder M k d) :
    choiceMultiplicity (binaryCharacterLead M k d e)=manuscriptDegrees 2 k d := by
  funext i
  change choiceMultiplicity (fun a : Fin M=>(e a).2.1) i=_
  rw [choiceMultiplicity_equiv_binary e (fun b : Fin (d+1)×CharacterIndex 2 k 1=>b.2.1) i]
  rw [repeated_character_lead_count]
  simp [manuscriptDegrees]

theorem binaryCharacter_total_degree (M k d : ℕ) (e : BinaryCharacterOrder M k d) :
    (∑i,manuscriptDegrees 2 k d i)=M := by
  rw [←binaryCharacter_multiplicities M k d e,sum_singleMultiplicity]

theorem binaryCharacter_triangular (M k d : ℕ) (e : BinaryCharacterOrder M k d)
    (a : Fin M) (i : Fin k) (hi : binaryCharacterLead M k d e a < i) :
    binaryCharacterCoefficients M k d e a i=0 :=
  characterVector_above 2 k 1 (e a).2 i hi

/-- Every binary normalized character has leading coefficient exactly one. -/
theorem binaryCharacter_leading_one (M k d : ℕ) (e : BinaryCharacterOrder M k d) (a : Fin M) :
    binaryCharacterCoefficients M k d e a (binaryCharacterLead M k d e a)=1 := by
  unfold binaryCharacterCoefficients binaryCharacterLead
  rw [characterVector_lead]
  have h : (e a).2.2.2.val=0 := by have := (e a).2.2.2.isLt;omega
  rw [h]
  rfl

/-- The source is the literal ordered product of all repeated binary
character signs, transported only along its proved total-degree equality. -/
def binaryCharacterReference (M k d : ℕ) (e : BinaryCharacterOrder M k d) :
    OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2)
      (∑i,manuscriptDegrees 2 k d i) (∑i,manuscriptDegrees 2 k d i) :=
  cochainDegreeEquiv (ZMod 2) (Fin k→ZMod 2) (∑i,manuscriptDegrees 2 k d i)
    (binaryCharacter_total_degree M k d e).symm
    (coordinateSignCochain M (∑i,manuscriptDegrees 2 k d i) (binaryCharacterCoefficients M k d e))

/-- The generic normalized triangular reference identity with explicitly
proved dimensions, so no artificial multiplicity hypothesis is hidden. -/
theorem staircasePullback_coordinateSign_of_counts (M k : ℕ) (n : Fin k→ℕ)
    (lead : Fin M→Fin k) (c : Fin M→Fin k→ZMod 2)
    (htri : ∀a i,lead a < i →c a i=0) (hcounts : choiceMultiplicity lead=n)
    (hN : (∑i,n i)=M) :
    staircaseProductPullback (ZMod 2) (ZMod 2) n n
      (cochainDegreeEquiv (ZMod 2) (Fin k→ZMod 2) (∑i,n i) hN.symm
        (coordinateSignCochain M (∑i,n i) c)) =
      (∏a,c a (lead a)) • productSignCochain n := by
  subst n
  exact staircasePullback_coordinateSign M k lead c htri

/-- Actual binary prime-power reference bridge. The full repeated character
product pulls back exactly to the sign-cup product at the manuscript degrees;
the leading scalar is one. No cohomology or reference premise is assumed. -/
theorem staircasePullback_binaryCharacterReference (M k d : ℕ) (e : BinaryCharacterOrder M k d) :
    staircaseProductPullback (ZMod 2) (ZMod 2) (manuscriptDegrees 2 k d) (manuscriptDegrees 2 k d)
      (binaryCharacterReference M k d e) = productSignCochain (manuscriptDegrees 2 k d) := by
  unfold binaryCharacterReference
  rw [staircasePullback_coordinateSign_of_counts M k (manuscriptDegrees 2 k d)
    (binaryCharacterLead M k d e) (binaryCharacterCoefficients M k d e)
    (binaryCharacter_triangular M k d e) (binaryCharacter_multiplicities M k d e)
    (binaryCharacter_total_degree M k d e)]
  simp only [binaryCharacter_leading_one,Finset.prod_const_one,one_smul]

end AsymptoticSierksma
