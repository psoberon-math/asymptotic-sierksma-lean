module

public import AsymptoticSierksma.ShiftedCharacterFamily
public import AsymptoticSierksma.PrimePowerDegrees

/-! A fixed enumeration of exactly the manuscript's repeated inverse-pair
characters, with the actual coordinate and total dimensions certified. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- One copy of each selected inverse-pair character, repeated d+1 times. -/
abbrev OddCharacterFactor (p m d : ℕ) :=
  Fin (d+1) × CharacterIndex p m ((p-1)/2)

abbrev oddCharacterLength (p m d : ℕ) [Fact p.Prime] : ℕ :=
  Fintype.card (OddCharacterFactor p m d)

/-- Fix an order once; no compatibility with coordinate order is assumed. -/
def oddCharacterOrder (p m d : ℕ) [Fact p.Prime] :
    Fin (oddCharacterLength p m d) ≃ OddCharacterFactor p m d :=
  (Fintype.equivFin (OddCharacterFactor p m d)).symm

def oddOrderedCharacterVector (p m d : ℕ) [Fact p.Prime]
    (a : Fin (oddCharacterLength p m d)) : Fin m → ZMod p :=
  characterVector p m ((p-1)/2) ((oddCharacterOrder p m d) a).2

def oddOrderedCharacterLead (p m d : ℕ) [Fact p.Prime]
    (a : Fin (oddCharacterLength p m d)) : Fin m :=
  ((oddCharacterOrder p m d) a).2.1

/-- Enumeration does not alter the exact multiplicity of any label. -/
theorem choiceMultiplicity_equiv {A B J : Type*} [Fintype A] [Fintype B]
    [DecidableEq J] (e : A ≃ B) (f : B → J) (j : J) :
    choiceMultiplicity (fun a => f (e a)) j = choiceMultiplicity f j := by
  classical
  unfold choiceMultiplicity
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun a => ⟨e a.val,a.property⟩
      invFun := fun b => ⟨e.symm b.val,by simpa using b.property⟩
      left_inv := by intro a; apply Subtype.ext; exact e.symm_apply_apply a.val
      right_inv := by intro b; apply Subtype.ext; exact e.apply_symm_apply b.val }

/-- The selected list has exactly the manuscript's winding cup degree in
coordinate i, with every repeated character counted. -/
theorem oddOrderedCharacterLead_count (p m d : ℕ) [Fact p.Prime] (i : Fin m) :
    choiceMultiplicity (oddOrderedCharacterLead p m d) i = manuscriptHalfDegrees p m d i := by
  unfold oddOrderedCharacterLead
  rw [choiceMultiplicity_equiv (oddCharacterOrder p m d)
    (fun a : OddCharacterFactor p m d => a.2.1) i]
  rw [repeated_character_lead_count]
  simp only [manuscriptHalfDegrees]
  ring

theorem oddOrderedCharacterVector_triangular (p m d : ℕ) [Fact p.Prime]
    (a : Fin (oddCharacterLength p m d)) (i : Fin m)
    (hi : oddOrderedCharacterLead p m d a < i) :
    oddOrderedCharacterVector p m d a i=0 :=
  characterVector_above p m ((p-1)/2) ((oddCharacterOrder p m d) a).2 i hi

theorem oddOrderedCharacterVector_lead_ne_zero (p m d : ℕ) [Fact p.Prime]
    (a : Fin (oddCharacterLength p m d)) :
    oddOrderedCharacterVector p m d a (oddOrderedCharacterLead p m d a) ≠ 0 := by
  apply characterVector_lead_ne_zero
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem oddOrderedCharacterLead_count_pos (p m d : ℕ) [Fact p.Prime] (hp : 2<p) (i : Fin m) :
    0<choiceMultiplicity (oddOrderedCharacterLead p m d) i := by
  rw [oddOrderedCharacterLead_count]
  exact manuscriptHalfDegrees_pos p m d hp i

/-- The actual dimensions of the staircase factors are the manuscript dimensions. -/
theorem oddReferenceDegrees_eq (p m d : ℕ) [Fact p.Prime] (hp : 2<p) :
    pairedMultiplicity (oddOrderedCharacterLead p m d)=manuscriptDegrees p m d := by
  funext i
  change 2*choiceMultiplicity (oddOrderedCharacterLead p m d) i = _
  rw [oddOrderedCharacterLead_count]
  exact congrFun (twice_manuscriptHalfDegrees p m d hp) i

/-- The original reference degree is exactly (p^m-1)(d+1). -/
theorem oddReferenceTotalDegree (p m d : ℕ) [Fact p.Prime] (hp : 2<p) :
    (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i)=(p^m-1)*(d+1) := by
  rw [oddReferenceDegrees_eq p m d hp]
  exact sum_manuscriptDegrees p m d (by omega)

theorem oddCharacterLength_pos (p m d : ℕ) [Fact p.Prime] (hp : 2<p) (hm : 0<m) :
    0<oddCharacterLength p m d := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨(0,⟨⟨0,hm⟩,(Fin.elim0,⟨0,by omega⟩)⟩)⟩

/-- The original explicit cochain: the ordered cup product of exactly all
selected character carries, each repeated d+1 times. -/
def oddCharacterReference (p m d : ℕ) [Fact p.Prime] :
    OrderedJoinCochain (ZMod p) (Fin m → ZMod p)
      (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i)
      (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i) :=
  topCharacterReference p (oddCharacterLength p m d) m
    (oddOrderedCharacterLead p m d) (oddOrderedCharacterVector p m d)

/-- Its leading scalar is a proved nonzero field element. -/
def oddCharacterReferenceScalar (p m d : ℕ) [Fact p.Prime] : ZMod p :=
  ∏a,oddOrderedCharacterVector p m d a (oddOrderedCharacterLead p m d a)

theorem oddCharacterReferenceScalar_ne_zero (p m d : ℕ) [Fact p.Prime] :
    oddCharacterReferenceScalar p m d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun a _ => oddOrderedCharacterVector_lead_ne_zero p m d a)

/-- Positive-length form of the generic shifted-reference theorem. -/
theorem staircase_shifted_character_reference_pos (p M k : ℕ) [Fact p.Prime]
    (hM : 0<M) (lead : Fin M → Fin k) (c : Fin M → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0)
    (hn : ∀i,0<choiceMultiplicity lead i)
    (t : Fin ((∑i,pairedMultiplicity lead i)+1) → Fin k → ZMod p) :
    ∃ v : ∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin k) (pairedMultiplicity lead)
        (productDeficientDegree (Fin k) (pairedMultiplicity lead) i),
      staircaseProductPullback (ZMod p) (ZMod p) (pairedMultiplicity lead) (pairedMultiplicity lead)
        (positionShiftCochain (ZMod p) (Fin k → ZMod p)
          (∑i,pairedMultiplicity lead i) (∑i,pairedMultiplicity lead i) t
          (topCharacterReference p M k lead c)) =
        (∏a,c a (lead a)) • productCarryCochain p (choiceMultiplicity lead) +
          productTopCoboundary (ZMod p) (ZMod p) k (pairedMultiplicity lead)
            (fun i => Nat.mul_pos (by omega : 0<2) (hn i)) v := by
  cases M with
  | zero => omega
  | succ M => exact staircase_shifted_character_reference p M k lead c htri hn t

/-- The exact repeated inverse-pair reference has the certified product
reference modulo the genuine signed product differential after every
independent original-position shift. No extra product-cohomology premise remains. -/
theorem oddCharacterReference_shifted_staircase (p m d : ℕ) [Fact p.Prime]
    (hp : 2<p) (hm : 0<m)
    (t : Fin ((∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i)+1) → Fin m → ZMod p) :
    ∃ v : ∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (pairedMultiplicity (oddOrderedCharacterLead p m d))
        (productDeficientDegree (Fin m) (pairedMultiplicity (oddOrderedCharacterLead p m d)) i),
      staircaseProductPullback (ZMod p) (ZMod p)
        (pairedMultiplicity (oddOrderedCharacterLead p m d))
        (pairedMultiplicity (oddOrderedCharacterLead p m d))
        (positionShiftCochain (ZMod p) (Fin m → ZMod p)
          (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i)
          (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i) t
          (oddCharacterReference p m d)) =
        oddCharacterReferenceScalar p m d •
          productCarryCochain p (choiceMultiplicity (oddOrderedCharacterLead p m d)) +
        productTopCoboundary (ZMod p) (ZMod p) m
          (pairedMultiplicity (oddOrderedCharacterLead p m d))
          (fun i => Nat.mul_pos (by omega : 0<2) (oddOrderedCharacterLead_count_pos p m d hp i)) v :=
  staircase_shifted_character_reference_pos p (oddCharacterLength p m d) m
    (oddCharacterLength_pos p m d hp hm)
    (oddOrderedCharacterLead p m d) (oddOrderedCharacterVector p m d)
    (oddOrderedCharacterVector_triangular p m d) (oddOrderedCharacterLead_count_pos p m d hp) t

/-- The canonical original character reference supplies exactly the shifted
partial-norm bridge consumed by the certified finite partition count. -/
theorem oddCharacterReference_root_shifted (p m d : ℕ) [Fact p.Prime]
    (hp : 2<p) (hm : 0<m)
    (t : Fin (∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i) → Fin m → ZMod p) :
    ∃ z ∈ rootedProductErrors p (choiceMultiplicity (oddOrderedCharacterLead p m d)),
      staircaseExpandedRoot p (choiceMultiplicity (oddOrderedCharacterLead p m d))
          (oddCharacterReference p m d) t =
        oddCharacterReferenceScalar p m d •
          rootedProductReference p (choiceMultiplicity (oddOrderedCharacterLead p m d)) + z := by
  let n := pairedMultiplicity (oddOrderedCharacterLead p m d)
  have hn : ∀i,0<n i := fun i => Nat.mul_pos (by omega : 0<2)
    (oddOrderedCharacterLead_count_pos p m d hp i)
  obtain ⟨v,hv⟩ := oddCharacterReference_shifted_staircase p m d hp hm (Fin.cons 0 t)
  let δv := productTopCoboundary (ZMod p) (ZMod p) m n hn v
  refine ⟨productRoot (ZMod p) (ZMod p) (Fin m) n δv,?_,?_⟩
  · exact productRoot_coboundary_mem_errors (ZMod p) (ZMod p) m n hn v
  · rw [← productRoot_shiftedStaircase]
    change productRoot (ZMod p) (ZMod p) (Fin m) n
      (staircaseProductPullback (ZMod p) (ZMod p) n n
        (positionShiftCochain (ZMod p) (Fin m → ZMod p) (∑i,n i) (∑i,n i)
          (Fin.cons 0 t) (oddCharacterReference p m d))) = _
    rw [hv,map_add,map_smul,productRoot_productCarryCochain]

end AsymptoticSierksma
