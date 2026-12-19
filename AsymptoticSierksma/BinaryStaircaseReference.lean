module
public import AsymptoticSierksma.StaircaseReference
public import AsymptoticSierksma.BinaryCounting
public import AsymptoticSierksma.PrimePowerDegrees
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I] {n : I→ℕ}

/-- Binary sign edges of a character are exactly coordinate-linear sign edges. -/
theorem signEdge_character (c x y : I→ZMod 2) :
    signEdge (∑i,c i*x i) (∑i,c i*y i)=∑i,c i*signEdge (x i) (y i) := by
  simp only [signEdge_eq_sub,mul_sub,Finset.sum_sub_distrib]

/-- The literal ordered product of coordinate-linear sign edges. -/
def coordinateSignProduct (M : ℕ) (c : Fin M→I→ZMod 2)
    (colors : Fin (M+1)→I→ZMod 2) : ZMod 2 :=
  ∏a : Fin M,∑i,c a i*signEdge (colors a.castSucc i) (colors a.succ i)

/-- The same product is exactly the product of the actual character signs. -/
theorem coordinateSignProduct_character (M : ℕ) (c : Fin M→I→ZMod 2)
    (colors : Fin (M+1)→I→ZMod 2) :
    coordinateSignProduct M c colors =
      ∏a : Fin M,signEdge (∑i,c a i*colors a.castSucc i) (∑i,c a i*colors a.succ i) := by
  simp only [coordinateSignProduct,signEdge_character]

def staircaseCoordinateSignProduct (M : ℕ) (hN : (∑i,n i)=M)
    (c : Fin M→I→ZMod 2) (colors : (i:I)→Fin (n i+1)→ZMod 2)
    (w : StaircaseWord n) : ZMod 2 :=
  coordinateSignProduct M c (fun t i=>colors i (staircaseVertex w (t.cast (by omega)) i))

/-- A nonzero coordinate edge consumes a step in that coordinate. -/
theorem staircaseSignEdge_ne_zero_step (w : StaircaseWord n)
    (colors : (i:I)→Fin (n i+1)→ZMod 2) (t : Fin (∑i,n i)) (i : I)
    (hc : signEdge (colors i (staircaseVertex w t.castSucc i))
      (colors i (staircaseVertex w t.succ i))≠0) : w.val t=i := by
  by_contra h
  have he := staircaseVertex_eq_of_step_ne w t i h
  exact hc (by simp [he,signEdge])

theorem staircaseCoordinateSignProduct_step (M : ℕ) (hN : (∑i,n i)=M)
    (c : Fin M→I→ZMod 2) (colors : (i:I)→Fin (n i+1)→ZMod 2)
    (w : StaircaseWord n) (hw : staircaseCoordinateSignProduct M hN c colors w≠0)
    (a : Fin M) : ∃i,c a i≠0 ∧ w.val (a.cast hN.symm)=i := by
  unfold staircaseCoordinateSignProduct coordinateSignProduct at hw
  have hf := (Finset.prod_ne_zero_iff.mp hw) a (Finset.mem_univ a)
  obtain ⟨i,hi,hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hcoeff,hedge⟩ := mul_ne_zero_iff.mp hterm
  exact ⟨i,hcoeff,staircaseSignEdge_ne_zero_step w colors (a.cast hN.symm) i hedge⟩

def singleStaircaseList {M : ℕ} (lead : Fin M→I) : StaircaseList (choiceMultiplicity lead) :=
  ⟨List.ofFn lead,fun i=>count_ofFn_word lead i⟩

def singleStaircaseWord {M : ℕ} (lead : Fin M→I) : StaircaseWord (choiceMultiplicity lead) :=
  staircaseListEquiv _ (singleStaircaseList lead)

theorem sum_singleMultiplicity {M : ℕ} (lead : Fin M→I) :
    (∑i,choiceMultiplicity lead i)=M := by
  rw [←staircaseList_length (singleStaircaseList lead)]
  simp [singleStaircaseList]

@[simp] theorem singleStaircaseWord_ofFn {M : ℕ} (lead : Fin M→I) :
    List.ofFn (singleStaircaseWord lead).val=List.ofFn lead := by
  exact congrArg Subtype.val ((staircaseListEquiv _).symm_apply_apply (singleStaircaseList lead))

theorem singleStaircaseWord_step {M : ℕ} (lead : Fin M→I) (a : Fin M) :
    (singleStaircaseWord lead).val (a.cast (sum_singleMultiplicity lead).symm)=lead a := by
  have h := congrArg (fun l : List I=>l[a.val]?) (singleStaircaseWord_ofFn lead)
  have ha : a.val<∑i,choiceMultiplicity lead i := by rw [sum_singleMultiplicity];exact a.isLt
  simp only [List.getElem?_ofFn,dif_pos ha,dif_pos a.isLt,Option.some.injEq] at h
  have hc : a.cast (sum_singleMultiplicity lead).symm=⟨a.val,ha⟩ := by
    apply Fin.ext
    simp
  rw [hc]
  exact h

/-- All integer orientation signs become one at the binary prime. -/
theorem staircaseSign_mod_two (w : StaircaseWord n) : (staircaseSign w : ZMod 2)=1 := by
  have h : (-1:ZMod 2)=1 := by decide
  simp only [staircaseSign,staircaseListSign,Int.cast_pow,Int.cast_neg,Int.cast_one,h,one_pow]

theorem staircaseCoordinateSignProduct_unique (M k : ℕ) {n : Fin k→ℕ}
    (hN : (∑i,n i)=M) (lead : Fin M→Fin k) (c : Fin M→Fin k→ZMod 2)
    (htri : ∀a i,lead a < i →c a i=0)
    (colors : (i:Fin k)→Fin (n i+1)→ZMod 2) (w₀ : StaircaseWord n)
    (h₀ : ∀a,w₀.val (a.cast hN.symm)=lead a) (w : StaircaseWord n)
    (hw : staircaseCoordinateSignProduct M hN c colors w≠0) : w=w₀ := by
  apply Subtype.ext
  apply choice_eq_leading_of_caps w₀.val w.val
  · intro t
    let a := t.cast hN
    obtain ⟨i,hc,hi⟩ := staircaseCoordinateSignProduct_step M hN c colors w hw a
    have hil : i≤lead a := by
      by_contra h
      exact hc (htri a i (lt_of_not_ge h))
    have ht : a.cast hN.symm=t := Fin.ext rfl
    rw [←ht,hi,h₀]
    exact hil
  · intro i
    simp only [choiceMultiplicity,w.property,w₀.property,le_refl]

/-- Only the actual step coordinate contributes to each edge. -/
theorem staircaseCoordinateSignProduct_leading (M : ℕ) (hN : (∑i,n i)=M)
    (lead : Fin M→I) (c : Fin M→I→ZMod 2)
    (colors : (i:I)→Fin (n i+1)→ZMod 2) (w : StaircaseWord n)
    (h₀ : ∀a,w.val (a.cast hN.symm)=lead a) :
    staircaseCoordinateSignProduct M hN c colors w =
      (∏a,c a (lead a))*∏a : Fin M,
        signEdge (colors (lead a) (staircaseVertex w ((a.cast hN.symm).castSucc) (lead a)))
          (colors (lead a) (staircaseVertex w ((a.cast hN.symm).succ) (lead a))) := by
  rw [←Finset.prod_mul_distrib]
  unfold staircaseCoordinateSignProduct coordinateSignProduct
  apply Finset.prod_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (lead a)]
  · rfl
  · intro i hi hne
    have hz : signEdge (colors i (staircaseVertex w ((a.cast hN.symm).castSucc) i))
        (colors i (staircaseVertex w ((a.cast hN.symm).succ) i))=0 := by
      by_contra hc
      have he := staircaseSignEdge_ne_zero_step w colors (a.cast hN.symm) i hc
      rw [h₀] at he
      exact hne he.symm
    exact mul_eq_zero_of_right (c a i) hz
  · simp

def coordinateSignSequence (colors : (i:I)→Fin (n i+1)→ZMod 2) (i:I) (j:ℕ) : ZMod 2 :=
  signEdge (colors i (Fin.ofNat (n i+1) j)) (colors i (Fin.ofNat (n i+1) (j+1)))

theorem singleStaircasePosition {M : ℕ} (lead : Fin M→I) (a : Fin M) (i:I) :
    staircasePosition (singleStaircaseWord lead) a.val i=((List.ofFn lead).take a.val).count i := by
  unfold staircasePosition
  rw [←count_take_ofFn_word (singleStaircaseWord lead).val a.val
    (by rw [sum_singleMultiplicity];omega),singleStaircaseWord_ofFn]

theorem singleStaircasePosition_succ {M : ℕ} (lead : Fin M→I) (a : Fin M) :
    staircasePosition (singleStaircaseWord lead) (a.val+1) (lead a)=
      ((List.ofFn lead).take a.val).count (lead a)+1 := by
  have h := staircasePosition_succ (singleStaircaseWord lead)
    (a.cast (sum_singleMultiplicity lead).symm) (lead a)
  simpa only [Fin.val_cast,singleStaircaseWord_step,ite_true,singleStaircasePosition] using h

theorem coordinateSignSequence_prod (colors : (i:I)→Fin (n i+1)→ZMod 2) (i:I) :
    (∏a : Fin (n i),coordinateSignSequence colors i a.val)=signCupCoefficient (n i) (colors i) := by
  unfold coordinateSignSequence signCupCoefficient
  apply Finset.prod_congr rfl
  intro a ha
  congr 1 <;> apply congrArg (colors i) <;> apply Fin.ext <;>
    change _ % (n i+1)=_ <;> rw [Nat.mod_eq_of_lt (by omega)] <;> rfl

theorem singleStaircaseSignFactors_product {M : ℕ} (lead : Fin M→I)
    (colors : (i:I)→Fin (choiceMultiplicity lead i+1)→ZMod 2) :
    (∏a : Fin M,signEdge
      (colors (lead a) (staircaseVertex (singleStaircaseWord lead)
        ((a.cast (sum_singleMultiplicity lead).symm).castSucc) (lead a)))
      (colors (lead a) (staircaseVertex (singleStaircaseWord lead)
        ((a.cast (sum_singleMultiplicity lead).symm).succ) (lead a)))) =
      ∏i,signCupCoefficient (choiceMultiplicity lead i) (colors i) := by
  simp only [staircaseVertex_eq_ofNat,Fin.val_castSucc,Fin.val_cast,Fin.val_succ,
    singleStaircasePosition,singleStaircasePosition_succ]
  change (∏a : Fin M,coordinateSignSequence colors (lead a)
    (((List.ofFn lead).take a.val).count (lead a))) = _
  calc
    _ = ∏a : Fin (List.ofFn lead).length,coordinateSignSequence colors ((List.ofFn lead).get a)
        (((List.ofFn lead).take a.val).count ((List.ofFn lead).get a)) := by
      symm
      apply Fintype.prod_equiv (finCongr List.length_ofFn)
      intro a
      simp only [List.get_eq_getElem,List.getElem_ofFn]
      rfl
    _ = ∏i,∏a : Fin ((List.ofFn lead).count i),coordinateSignSequence colors i a.val :=
      prod_occurrence_rank (List.ofFn lead) (coordinateSignSequence colors)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [←coordinateSignSequence_prod colors i]
      apply Fintype.prod_equiv (finCongr (count_ofFn_word lead i))
      intro a
      rfl

/-- An actual invariant cochain equal to the ordered product of character signs. -/
def coordinateSignCochain (M N : ℕ) (c : Fin M→I→ZMod 2) :
    OrderedJoinCochain (ZMod 2) (I→ZMod 2) N M :=
  ⟨fun σ=>coordinateSignProduct M c σ.colors,by
    intro σ t
    unfold coordinateSignProduct
    apply Finset.prod_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro i hi
    change c a i*signEdge (_+t i) (_+t i)=_
    rw [signEdge_translate]⟩

theorem coordinateSignCochain_staircase (M : ℕ) (hN : (∑i,n i)=M)
    (c : Fin M→I→ZMod 2) (σ : ProductJoinCell n n (ZMod 2)) (w : StaircaseWord n) :
    cochainDegreeEquiv (ZMod 2) (I→ZMod 2) (∑i,n i) hN.symm
      (coordinateSignCochain M (∑i,n i) c) (staircaseCell σ w).toJoin =
      staircaseCoordinateSignProduct M hN c (fun i=>(σ i).colors) w := by
  rw [cochainDegreeEquiv_apply]
  change coordinateSignProduct M c ((staircaseCell σ w).toJoin.castDegree hN).colors = _
  unfold staircaseCoordinateSignProduct coordinateSignProduct
  apply Finset.prod_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  simp only [OrderedJoinFace.colors_castDegree,staircaseCell,OrderedProductFace.toJoin]

/-- Exact binary staircase reference identity. Dimension caps force the single
prescribed step word, and every remaining coordinate sign occurs once. -/
theorem staircasePullback_coordinateSign (M k : ℕ) (lead : Fin M→Fin k)
    (c : Fin M→Fin k→ZMod 2) (htri : ∀a i,lead a < i →c a i=0) :
    staircaseProductPullback (ZMod 2) (ZMod 2) (choiceMultiplicity lead) (choiceMultiplicity lead)
      (cochainDegreeEquiv (ZMod 2) (Fin k→ZMod 2) (∑i,choiceMultiplicity lead i)
        (sum_singleMultiplicity lead).symm
        (coordinateSignCochain M (∑i,choiceMultiplicity lead i) c)) =
      (∏a,c a (lead a)) • productSignCochain (choiceMultiplicity lead) := by
  apply Subtype.ext
  funext σ
  rw [staircaseProductPullback_apply]
  simp_rw [coordinateSignCochain_staircase M (sum_singleMultiplicity lead) c σ]
  rw [Finset.sum_eq_single (singleStaircaseWord lead)]
  · rw [staircaseSign_mod_two,one_mul,staircaseCoordinateSignProduct_leading M
      (sum_singleMultiplicity lead) lead c (fun i=>(σ i).colors) (singleStaircaseWord lead)
      (singleStaircaseWord_step lead)]
    rw [singleStaircaseSignFactors_product (M:=M) lead (fun i=>(σ i).colors)]
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,productSignCochain,
      productCochainEquiv_tprod,signCupCochain]
  · intro w hw hne
    have hz : staircaseCoordinateSignProduct M (sum_singleMultiplicity lead) c
        (fun i=>(σ i).colors) w=0 := by
      by_contra h
      exact hne (staircaseCoordinateSignProduct_unique M k (sum_singleMultiplicity lead) lead c htri
        (fun i=>(σ i).colors) (singleStaircaseWord lead) (singleStaircaseWord_step lead) w h)
    rw [hz,mul_zero]
  · simp

end AsymptoticSierksma
