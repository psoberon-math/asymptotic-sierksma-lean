module

public import AsymptoticSierksma.StaircaseProduct
public import AsymptoticSierksma.StaircaseCochainBridge
public import AsymptoticSierksma.CharacterProduct
public import AsymptoticSierksma.CarryNormalized
public import AsymptoticSierksma.StaircasePairedSign
public import AsymptoticSierksma.UniformCupFamily
public import AsymptoticSierksma.OccurrenceProduct

/-! Evaluation of normalized coordinate carry products on actual staircase
simplices. Triangular support forces the unique paired-step path. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {n : I → ℕ}

/-- A coordinate that does not move at a step has identical consecutive
vertex coordinates in the actual staircase simplex. -/
theorem staircaseVertex_eq_of_step_ne (w : StaircaseWord n)
    (t : Fin (∑i,n i)) (i : I) (h : w.val t ≠ i) :
    staircaseVertex w t.castSucc i = staircaseVertex w t.succ i := by
  apply Fin.ext
  change staircasePosition w t.val i = staircasePosition w (t.val+1) i
  rw [staircasePosition_succ w t i, ite_eq_right h, add_zero]

/-- A nonzero coordinate carry consumes both steps in that coordinate. -/
theorem staircaseCarry_ne_zero_steps (p : ℕ) (w : StaircaseWord n)
    (colors : (i : I) → Fin (n i+1) → ZMod p) (s : ℕ) (hs : s+2≤∑i,n i)
    (i : I)
    (hc : carry p
      (colors i (staircaseVertex w ⟨s,by omega⟩ i))
      (colors i (staircaseVertex w ⟨s+1,by omega⟩ i))
      (colors i (staircaseVertex w ⟨s+2,by omega⟩ i)) ≠ 0) :
    w.val ⟨s,by omega⟩ = i ∧ w.val ⟨s+1,by omega⟩ = i := by
  constructor
  · by_contra h
    have he := staircaseVertex_eq_of_step_ne w (⟨s,by omega⟩) i h
    apply hc
    have he' : staircaseVertex w ⟨s,by omega⟩ i =
        staircaseVertex w ⟨s+1,by omega⟩ i := he
    rw [he',carry_repeat_left]
  · by_contra h
    have he := staircaseVertex_eq_of_step_ne w (⟨s+1,by omega⟩) i h
    apply hc
    have he' : staircaseVertex w ⟨s+1,by omega⟩ i =
        staircaseVertex w ⟨s+2,by omega⟩ i := he
    rw [he',carry_repeat_right]

/-- The literal consecutive-triangle product of coordinate-linear carries. -/
def coordinateCarryProduct (p M : ℕ) (c : Fin M → I → ZMod p)
    (colors : Fin (2*M+1) → I → ZMod p) : ZMod p :=
  ∏ a : Fin M, ∑ i, c a i * carry p
    (colors ⟨2*a.val,by omega⟩ i)
    (colors ⟨2*a.val+1,by omega⟩ i)
    (colors ⟨2*a.val+2,by omega⟩ i)

/-- Its value on the actual color list of a staircase simplex. -/
def staircaseCoordinateCarryProduct (p M : ℕ) (hN : (∑i,n i)=2*M)
    (c : Fin M → I → ZMod p) (colors : (i : I) → Fin (n i+1) → ZMod p)
    (w : StaircaseWord n) : ZMod p :=
  coordinateCarryProduct p M c (fun t i => colors i (staircaseVertex w (t.cast (by omega)) i))

/-- If one coordinate-linear carry is nonzero, both path steps have the
same label and its coefficient is nonzero. -/
theorem staircaseCoordinateCarryProduct_step (p M : ℕ) [Fact p.Prime]
    (hN : (∑i,n i)=2*M) (c : Fin M → I → ZMod p)
    (colors : (i : I) → Fin (n i+1) → ZMod p) (w : StaircaseWord n)
    (hw : staircaseCoordinateCarryProduct p M hN c colors w ≠ 0) (a : Fin M) :
    ∃ i, c a i ≠ 0 ∧ w.val ⟨2*a.val,by omega⟩=i ∧
      w.val ⟨2*a.val+1,by omega⟩=i := by
  unfold staircaseCoordinateCarryProduct coordinateCarryProduct at hw
  have hf := (Finset.prod_ne_zero_iff.mp hw) a (Finset.mem_univ a)
  obtain ⟨i,hi,hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hcoeff,hcarry⟩ := mul_ne_zero_iff.mp hterm
  have hs := staircaseCarry_ne_zero_steps p w colors (2*a.val) (by omega) i hcarry
  exact ⟨i,hcoeff,hs.1,hs.2⟩

/-- Triangular coefficient support forces a nonzero staircase term to be
exactly the prescribed paired-step path; dimension caps are actual word counts. -/
theorem staircaseCoordinateCarryProduct_unique (p M k : ℕ) [Fact p.Prime]
    {n : Fin k → ℕ} (hN : (∑i,n i)=2*M)
    (lead : Fin M → Fin k) (c : Fin M → Fin k → ZMod p)
    (htri : ∀ a i, lead a < i → c a i = 0)
    (colors : (i : Fin k) → Fin (n i+1) → ZMod p)
    (w₀ : StaircaseWord n)
    (h₀ : ∀ a : Fin M, w₀.val ⟨2*a.val,by omega⟩=lead a)
    (h₁ : ∀ a : Fin M, w₀.val ⟨2*a.val+1,by omega⟩=lead a)
    (w : StaircaseWord n)
    (hw : staircaseCoordinateCarryProduct p M hN c colors w ≠ 0) : w=w₀ := by
  apply Subtype.ext
  apply choice_eq_leading_of_caps w₀.val w.val
  · intro t
    let a : Fin M := ⟨t.val/2,by have := t.isLt; omega⟩
    obtain ⟨i,hc,hi₀,hi₁⟩ := staircaseCoordinateCarryProduct_step p M hN c colors w hw a
    have hil : i ≤ lead a := by
      by_contra h
      exact hc (htri a i (lt_of_not_ge h))
    have he : t.val=2*a.val ∨ t.val=2*a.val+1 := by
      dsimp [a]
      omega
    rcases he with he | he
    · have ht : t=⟨2*a.val,by omega⟩ := Fin.ext he
      rw [ht,hi₀,h₀]
      exact hil
    · have ht : t=⟨2*a.val+1,by omega⟩ := Fin.ext he
      rw [ht,hi₁,h₁]
      exact hil
  · intro i
    simp only [choiceMultiplicity,w.property,w₀.property,le_refl]

/-- All nonleading coordinate terms vanish on a paired path. -/
theorem staircaseCoordinateCarryProduct_paired (p M : ℕ) [Fact p.Prime]
    (hN : (∑i,n i)=2*M) (lead : Fin M → I) (c : Fin M → I → ZMod p)
    (colors : (i : I) → Fin (n i+1) → ZMod p) (w : StaircaseWord n)
    (h₀ : ∀a : Fin M, w.val ⟨2*a.val,by omega⟩=lead a) :
    staircaseCoordinateCarryProduct p M hN c colors w =
      (∏a,c a (lead a)) * ∏a : Fin M, carry p
        (colors (lead a) (staircaseVertex w ⟨2*a.val,by omega⟩ (lead a)))
        (colors (lead a) (staircaseVertex w ⟨2*a.val+1,by omega⟩ (lead a)))
        (colors (lead a) (staircaseVertex w ⟨2*a.val+2,by omega⟩ (lead a))) := by
  rw [← Finset.prod_mul_distrib]
  unfold staircaseCoordinateCarryProduct coordinateCarryProduct
  apply Finset.prod_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (lead a)]
  · rfl
  · intro i hi hne
    have hz : carry p
        (colors i (staircaseVertex w ⟨2*a.val,by omega⟩ i))
        (colors i (staircaseVertex w ⟨2*a.val+1,by omega⟩ i))
        (colors i (staircaseVertex w ⟨2*a.val+2,by omega⟩ i)) = 0 := by
      by_contra hc
      have he := (staircaseCarry_ne_zero_steps p w colors (2*a.val) (by omega) i hc).1
      rw [h₀] at he
      exact hne he.symm
    exact mul_eq_zero_of_right (c a i) hz
  · simp

/-- The full signed staircase sum reduces to the single paired path. -/
theorem sum_staircaseCoordinateCarryProduct (p M k : ℕ) [Fact p.Prime]
    {n : Fin k → ℕ} (hN : (∑i,n i)=2*M)
    (lead : Fin M → Fin k) (c : Fin M → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0)
    (colors : (i : Fin k) → Fin (n i+1) → ZMod p)
    (w₀ : StaircaseWord n)
    (h₀ : ∀a : Fin M, w₀.val ⟨2*a.val,by omega⟩=lead a)
    (h₁ : ∀a : Fin M, w₀.val ⟨2*a.val+1,by omega⟩=lead a)
    (hsign : staircaseSign w₀=1) :
    (∑w : StaircaseWord n, (staircaseSign w : ZMod p) *
      staircaseCoordinateCarryProduct p M hN c colors w) =
        staircaseCoordinateCarryProduct p M hN c colors w₀ := by
  rw [Finset.sum_eq_single w₀]
  · rw [hsign,Int.cast_one,one_mul]
  · intro w hw hne
    have hz : staircaseCoordinateCarryProduct p M hN c colors w=0 := by
      by_contra h
      exact hne (staircaseCoordinateCarryProduct_unique p M k hN lead c htri colors w₀ h₀ h₁ w h)
    rw [hz,mul_zero]
  · simp

/-- The prescribed real dimension in each coordinate of an ordered list
of degree-two factors. -/
abbrev pairedMultiplicity {M : ℕ} (lead : Fin M → I) (i : I) : ℕ :=
  2*choiceMultiplicity lead i

def pairedStaircaseList {M : ℕ} (lead : Fin M → I) : StaircaseList (pairedMultiplicity lead) :=
  ⟨pairedSteps (List.ofFn lead), fun i => by simp [pairedMultiplicity,count_ofFn_word,choiceMultiplicity]⟩

def pairedStaircaseWord {M : ℕ} (lead : Fin M → I) : StaircaseWord (pairedMultiplicity lead) :=
  staircaseListEquiv _ (pairedStaircaseList lead)

theorem sum_pairedMultiplicity {M : ℕ} (lead : Fin M → I) :
    (∑i,pairedMultiplicity lead i)=2*M := by
  rw [← staircaseList_length (pairedStaircaseList lead)]
  simp [pairedStaircaseList]

@[simp]
theorem pairedStaircaseWord_ofFn {M : ℕ} (lead : Fin M → I) :
    List.ofFn (pairedStaircaseWord lead).val = pairedSteps (List.ofFn lead) := by
  exact congrArg Subtype.val ((staircaseListEquiv _).symm_apply_apply (pairedStaircaseList lead))

@[simp]
theorem pairedStaircaseWord_sign {M : ℕ} (lead : Fin M → I) :
    staircaseSign (pairedStaircaseWord lead)=1 := by
  rw [staircaseSign,pairedStaircaseWord_ofFn,pairedSteps_sign]

theorem pairedSteps_getElem_even {J : Type*} (l : List J) (j : ℕ) (hj : j<l.length) :
    (pairedSteps l)[2*j]'(by simp;omega) = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [pairedSteps_cons,Nat.mul_succ,List.getElem_cons_succ] using ih j (by simpa using hj)

theorem pairedSteps_getElem_odd {J : Type*} (l : List J) (j : ℕ) (hj : j<l.length) :
    (pairedSteps l)[2*j+1]'(by simp;omega) = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [pairedSteps_cons,Nat.mul_succ,List.getElem_cons_succ] using ih j (by simpa using hj)

theorem pairedStaircaseWord_even {M : ℕ} (lead : Fin M → I) (a : Fin M) :
    (pairedStaircaseWord lead).val ⟨2*a.val,by rw [sum_pairedMultiplicity];omega⟩=lead a := by
  have h := pairedSteps_getElem_even (List.ofFn lead) a.val (by simpa using a.isLt)
  simpa only [← pairedStaircaseWord_ofFn, List.getElem_ofFn] using h

theorem pairedStaircaseWord_odd {M : ℕ} (lead : Fin M → I) (a : Fin M) :
    (pairedStaircaseWord lead).val ⟨2*a.val+1,by rw [sum_pairedMultiplicity];omega⟩=lead a := by
  have h := pairedSteps_getElem_odd (List.ofFn lead) a.val (by simpa using a.isLt)
  simpa only [← pairedStaircaseWord_ofFn, List.getElem_ofFn] using h

/-- At the start of a paired block, each coordinate has advanced twice its
number of earlier occurrences in the factor list. -/
theorem pairedStaircasePosition_even {M : ℕ} (lead : Fin M → I) (a : Fin M) (i : I) :
    staircasePosition (pairedStaircaseWord lead) (2*a.val) i =
      2*((List.ofFn lead).take a.val).count i := by
  unfold staircasePosition
  rw [← count_take_ofFn_word (pairedStaircaseWord lead).val (2*a.val) (by rw [sum_pairedMultiplicity];omega),
    pairedStaircaseWord_ofFn, pairedSteps_prefix_count]

theorem pairedStaircasePosition_one {M : ℕ} (lead : Fin M → I) (a : Fin M) :
    staircasePosition (pairedStaircaseWord lead) (2*a.val+1) (lead a) =
      2*((List.ofFn lead).take a.val).count (lead a)+1 := by
  rw [staircasePosition_succ (pairedStaircaseWord lead)
    (⟨2*a.val,by rw [sum_pairedMultiplicity];omega⟩),
    pairedStaircaseWord_even,ite_eq_left rfl,pairedStaircasePosition_even]

theorem pairedStaircasePosition_two {M : ℕ} (lead : Fin M → I) (a : Fin M) :
    staircasePosition (pairedStaircaseWord lead) (2*a.val+2) (lead a) =
      2*((List.ofFn lead).take a.val).count (lead a)+2 := by
  rw [show 2*a.val+2=(2*a.val+1)+1 by omega,
    staircasePosition_succ (pairedStaircaseWord lead)
    (⟨2*a.val+1,by rw [sum_pairedMultiplicity];omega⟩),
    pairedStaircaseWord_odd,ite_eq_left rfl,pairedStaircasePosition_one]

/-- Evaluating a bounded staircase coordinate can use its exact natural
position without retaining dependent bound proofs. -/
theorem staircaseVertex_eq_ofNat (w : StaircaseWord n)
    (t : Fin ((∑i,n i)+1)) (i : I) :
    staircaseVertex w t i = Fin.ofNat (n i+1) (staircasePosition w t.val i) := by
  apply Fin.ext
  change staircasePosition w t.val i = staircasePosition w t.val i % (n i+1)
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (staircasePosition_le w t.val i))]

/-- The coordinate-linear carry product on genuine ordered orbit cochains. -/
def coordinateCarryCochain (p M N : ℕ) [Fact p.Prime]
    (c : Fin M → I → ZMod p) : OrderedJoinCochain (ZMod p) (I → ZMod p) N (2*M) :=
  ⟨fun σ => coordinateCarryProduct p M c σ.colors, by
    intro σ t
    unfold coordinateCarryProduct
    apply Finset.prod_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro i hi
    change c a i * carry p (_+t i) (_+t i) (_+t i) = _
    rw [carry_translate]⟩

@[simp]
theorem coordinateCarryCochain_apply (p M N : ℕ) [Fact p.Prime]
    (c : Fin M → I → ZMod p) (σ : OrderedJoinFace N (2*M) (I → ZMod p)) :
    coordinateCarryCochain p M N c σ = coordinateCarryProduct p M c σ.colors := rfl

/-- Its degree-matched evaluation on each actual staircase simplex. -/
theorem coordinateCarryCochain_staircase (p M : ℕ) [Fact p.Prime]
    (hN : (∑i,n i)=2*M) (c : Fin M → I → ZMod p)
    (σ : ProductJoinCell n n (ZMod p)) (w : StaircaseWord n) :
    cochainDegreeEquiv (ZMod p) (I → ZMod p) (∑i,n i) hN.symm
      (coordinateCarryCochain p M (∑i,n i) c) (staircaseCell σ w).toJoin =
      staircaseCoordinateCarryProduct p M hN c (fun i => (σ i).colors) w := by
  rw [cochainDegreeEquiv_apply,coordinateCarryCochain_apply]
  unfold coordinateCarryProduct staircaseCoordinateCarryProduct
  apply Finset.prod_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  simp only [OrderedJoinFace.colors_castDegree,staircaseCell,OrderedProductFace.toJoin]

/-- The carry of the j-th pair in one coordinate, using total evaluation
of a finite color list at natural indices. -/
def coordinateCarrySequence (p : ℕ) (colors : (i : I) → Fin (n i+1) → ZMod p)
    (i : I) (j : ℕ) : ZMod p :=
  carry p (colors i (Fin.ofNat (n i+1) (2*j)))
    (colors i (Fin.ofNat (n i+1) (2*j+1)))
    (colors i (Fin.ofNat (n i+1) (2*j+2)))

theorem pairedStaircaseCarryFactors {M : ℕ} (p : ℕ) (lead : Fin M → I)
    (colors : (i : I) → Fin (pairedMultiplicity lead i+1) → ZMod p) :
    (∏a : Fin M, carry p
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val+1,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val+2,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))) =
    ∏a : Fin M, coordinateCarrySequence p colors (lead a)
      (((List.ofFn lead).take a.val).count (lead a)) := by
  apply Finset.prod_congr rfl
  intro a ha
  simp only [staircaseVertex_eq_ofNat,Fin.val_mk,pairedStaircasePosition_even,
    pairedStaircasePosition_one,pairedStaircasePosition_two,coordinateCarrySequence]

/-- Consecutive coordinate carries are exactly the manuscript's carry cup power. -/
theorem coordinateCarrySequence_prod (p : ℕ) (k : I → ℕ)
    (colors : (i : I) → Fin (2*k i+1) → ZMod p) (i : I) :
    (∏a : Fin (k i), coordinateCarrySequence p colors i a.val) =
      carryCupCoefficient p (k i) (colors i) := by
  unfold carryCupCoefficient coordinateCarrySequence
  apply Finset.prod_congr rfl
  intro a ha
  congr 2 <;> apply Fin.ext <;> change _ % (2*k i+1)=_ <;>
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The degree-two coordinate-linear combination used before taking the
ordered cup product. -/
def coordinateCarryLinear (p N : ℕ) [Fact p.Prime] (c : I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N 2 :=
  ⟨fun σ => ∑i,c i * carry p (σ.colors 0 i) (σ.colors 1 i) (σ.colors 2 i), by
    intro σ t
    apply Finset.sum_congr rfl
    intro i hi
    change c i * carry p (_+t i) (_+t i) (_+t i) = _
    rw [carry_translate]⟩

/-- The concrete consecutive-triangle formula is the genuine finite
Alexander--Whitney cup product of the coordinate-linear factors. -/
theorem coordinateCarryCochain_eq_uniformCupFamily (p M N : ℕ) [Fact p.Prime]
    (c : Fin M → I → ZMod p) :
    coordinateCarryCochain p M N c =
      uniformCupFamily (ZMod p) (I → ZMod p) N 1 M
        (fun a => coordinateCarryLinear p N (c a)) := by
  induction M with
  | zero =>
    apply Subtype.ext
    funext σ
    simp [coordinateCarryCochain,coordinateCarryProduct,uniformCupFamily]
  | succ M ih =>
    apply Subtype.ext
    funext σ
    simp only [uniformCupFamily,← ih,cochainDegreeEquiv_apply,orderedCup_apply,
      coordinateCarryCochain_apply]
    unfold coordinateCarryProduct
    rw [Fin.prod_univ_succ]
    congr 1
    · simp [coordinateCarryLinear,OrderedJoinFace.segment,OrderedJoinFace.colors_castDegree]
    · apply Finset.prod_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro i hi
      simp only [OrderedJoinFace.segment,OrderedJoinFace.colors_castDegree]
      congr 4 <;> apply congrArg (fun t => σ.colors t i) <;>
        apply Fin.ext <;> simp only [Fin.val_cast,Fin.val_mk,Fin.val_succ] <;> omega

/-- The paired path visits the consecutive carry triangles in each
coordinate exactly once, in their original order. -/
theorem pairedStaircaseCarryFactors_product {M : ℕ} (p : ℕ) (lead : Fin M → I)
    (colors : (i : I) → Fin (pairedMultiplicity lead i+1) → ZMod p) :
    (∏a : Fin M, carry p
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val+1,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))
      (colors (lead a) (staircaseVertex (pairedStaircaseWord lead)
        ⟨2*a.val+2,by rw [sum_pairedMultiplicity];omega⟩ (lead a)))) =
    ∏i,carryCupCoefficient p (choiceMultiplicity lead i) (colors i) := by
  rw [pairedStaircaseCarryFactors]
  calc
    _ = ∏a : Fin (List.ofFn lead).length,
        coordinateCarrySequence p colors ((List.ofFn lead).get a)
          (((List.ofFn lead).take a.val).count ((List.ofFn lead).get a)) := by
      symm
      apply Fintype.prod_equiv (finCongr (List.length_ofFn))
      intro a
      simp only [List.get_eq_getElem,List.getElem_ofFn]
      rfl
    _ = ∏i,∏a : Fin ((List.ofFn lead).count i), coordinateCarrySequence p colors i a.val :=
      prod_occurrence_rank (List.ofFn lead) (coordinateCarrySequence p colors)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← coordinateCarrySequence_prod p (choiceMultiplicity lead) colors i]
      apply Fintype.prod_equiv (finCongr (count_ofFn_word lead i))
      intro a
      rfl

/-- The signed staircase pullback of a triangular family of coordinate
carry classes is exactly its leading scalar times the genuine cyclic
reference product. This is a cochain identity, not just a class equality. -/
theorem staircasePullback_coordinateCarry (p M k : ℕ) [Fact p.Prime]
    (lead : Fin M → Fin k) (c : Fin M → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0) :
    staircaseProductPullback (ZMod p) (ZMod p) (pairedMultiplicity lead) (pairedMultiplicity lead)
      (cochainDegreeEquiv (ZMod p) (Fin k → ZMod p) (∑i,pairedMultiplicity lead i)
        (sum_pairedMultiplicity lead).symm
        (coordinateCarryCochain p M (∑i,pairedMultiplicity lead i) c)) =
      (∏a,c a (lead a)) • productCarryCochain p (choiceMultiplicity lead) := by
  apply Subtype.ext
  funext σ
  rw [staircaseProductPullback_apply]
  simp_rw [coordinateCarryCochain_staircase p M (sum_pairedMultiplicity lead) c σ]
  trans staircaseCoordinateCarryProduct p M (sum_pairedMultiplicity lead) c
    (fun i => (σ i).colors) (pairedStaircaseWord lead)
  · convert sum_staircaseCoordinateCarryProduct p M k (sum_pairedMultiplicity lead) lead c htri
      (fun i => (σ i).colors) (pairedStaircaseWord lead)
      (pairedStaircaseWord_even lead) (pairedStaircaseWord_odd lead) (pairedStaircaseWord_sign lead) using 1
    apply Finset.sum_congr
    · ext w; simp
    · intro w hw; rfl
  · rw [staircaseCoordinateCarryProduct_paired p M (sum_pairedMultiplicity lead) lead c
    (fun i => (σ i).colors) (pairedStaircaseWord lead) (pairedStaircaseWord_even lead),
    pairedStaircaseCarryFactors_product p lead (fun i => (σ i).colors)]
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,productCarryCochain,
      productCochainEquiv_tprod,carryCupCochain]

end AsymptoticSierksma
