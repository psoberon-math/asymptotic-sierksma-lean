module
public import AsymptoticSierksma.BinaryCharacterReference
public import AsymptoticSierksma.ShiftedCharacterFamily
public import AsymptoticSierksma.SignTupleCochains
public import AsymptoticSierksma.UniformTupleCupProduct
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The binary character edge is already coordinate-linear, on the nose. -/
def coordinateSignLinear (N : ℕ) (c : I→ZMod 2) :
    OrderedJoinCochain (ZMod 2) (I→ZMod 2) N 1 :=
  ⟨fun σ=>∑i,c i*signEdge (σ.colors 0 i) (σ.colors 1 i),by
    intro σ t
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (c i * ·) (signEdge_translate _ _ _)⟩

theorem coordinateSignLinear_closed (N : ℕ) (c : I→ZMod 2) :
    joinCoboundary (ZMod 2) (I→ZMod 2) N 1 (coordinateSignLinear N c)=0 := by
  apply Subtype.ext
  funext σ
  simp [joinCoboundary_apply,coordinateSignLinear,Fin.sum_univ_succ,
    OrderedJoinFace.delete,Fin.succAbove,signEdge_eq_sub,mul_sub,Finset.sum_sub_distrib]
  have h2 (x : ZMod 2) : x+x=0 := CharTwo.add_self_eq_zero x
  linear_combination h2 (∑ i,c i*σ.colors 0 i) - h2 (∑ i,c i*σ.colors 2 i)

/-- The recursive ordered cup is the literal consecutive-face product. -/
theorem uniformCupFamily_apply_prod (F H : Type*) [Field F] [AddCommGroup H]
    (N e M : ℕ) (u : Fin M→OrderedJoinCochain F H N (e+1))
    (σ : OrderedJoinFace N ((e+1)*M) H) :
    uniformCupFamily F H N e M u σ =
      ∏a,u a (σ.segment ((e+1)*a.val) (e+1)
        (by have := Nat.mul_le_mul_left (e+1) (Nat.succ_le_of_lt a.isLt);nlinarith)) := by
  induction M with
  | zero => simp [uniformCupFamily]
  | succ M ih =>
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree,ih,Fin.prod_univ_succ]
    apply congrArg₂ (·*·)
    · rfl
    · apply Finset.prod_congr rfl
      intro a ha
      apply congrArg (u a.succ)
      apply OrderedJoinFace.ext
      · apply DFunLike.ext
        intro j
        apply congrArg σ.positions
        apply Fin.ext
        simp [OrderedJoinFace.segment]
        ring
      · funext j
        apply congrArg σ.colors
        apply Fin.ext
        simp [OrderedJoinFace.segment]
        ring

/-- The literal sign product is its actual Alexander--Whitney cup family. -/
theorem coordinateSignCochain_eq_uniformCupFamily (M N : ℕ) (c : Fin M→I→ZMod 2) :
    coordinateSignCochain M N c =
      cochainDegreeEquiv (ZMod 2) (I→ZMod 2) N (by omega : (0+1)*M=M)
        (uniformCupFamily (ZMod 2) (I→ZMod 2) N 0 M
          (fun a=>coordinateSignLinear N (c a))) := by
  apply Subtype.ext
  funext σ
  rw [cochainDegreeEquiv_apply,uniformCupFamily_apply_prod]
  change coordinateSignProduct M c σ.colors = _
  unfold coordinateSignProduct
  apply Finset.prod_congr rfl
  intro a ha
  simp only [coordinateSignLinear,OrderedJoinFace.segment_castDegree,OrderedJoinFace.segment,OrderedJoinFace.colors_castDegree]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2 <;> apply congrArg (fun t=>σ.colors t i) <;> apply Fin.ext <;> simp

/-- A direct bridge from the full character product to the tuple cup used
by the geometric local primitive construction. -/
theorem uniformTupleCup_characterSigns (M : ℕ) (c : Fin M→I→ZMod 2)
    (colors : Fin ((0+1)*M+1)→I→ZMod 2) :
    uniformTupleCup 0 M (fun a=>signTupleEdge (fun x=>∑i,c a i*x i)) colors =
      coordinateSignProduct M c (fun j=>colors ⟨j.val,by simpa using j.isLt⟩) := by
  rw [uniformTupleCup_eq_prod,coordinateSignProduct_character]
  apply Finset.prod_congr rfl
  intro a ha
  simp only [signTupleEdge,tupleSegment]
  congr 2 <;> funext i <;>
    congr 1 <;> apply congrArg (fun t=>colors t i) <;> apply Fin.ext <;> simp

/-- The degree-zero correction is independent of colors, hence descends
under simultaneous color translation without any additional invariance premise. -/
def shiftedSignCoordinatePrimitive (N : ℕ) (c : I→ZMod 2)
    (t : Fin (N+1)→I→ZMod 2) : OrderedJoinCochain (ZMod 2) (I→ZMod 2) N 0 :=
  ⟨fun σ=> -(∑i,c i*t (σ.positions 0) i),by intro σ g;rfl⟩

theorem shiftedSignCoordinatePrimitive_coboundary (N : ℕ) (c : I→ZMod 2)
    (t : Fin (N+1)→I→ZMod 2) :
    joinCoboundary (ZMod 2) (I→ZMod 2) N 0 (shiftedSignCoordinatePrimitive N c t) =
      positionShiftCochain (ZMod 2) (I→ZMod 2) N 1 t (coordinateSignLinear N c) -
        coordinateSignLinear N c := by
  apply Subtype.ext
  funext σ
  simp [joinCoboundary_apply,shiftedSignCoordinatePrimitive,coordinateSignLinear,
    positionShiftCochain,OrderedJoinFace.positionShift,OrderedJoinFace.delete,
    Fin.sum_univ_succ,Fin.succAbove,signEdge_eq_sub,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring_nf
  simp only [ZMod.neg_eq_self_mod_two]

/-- An explicit simultaneous transgression for arbitrary original-position shifts. -/
def shiftedSignFamilyPrimitive (N M : ℕ) (c : Fin (M+1)→I→ZMod 2)
    (t : Fin (N+1)→I→ZMod 2) : OrderedJoinCochain (ZMod 2) (I→ZMod 2) N M :=
  cochainDegreeEquiv (ZMod 2) (I→ZMod 2) N (by omega : (0+1)*M+0=M)
    (uniformCupFamilyPrimitive (ZMod 2) (I→ZMod 2) N 0 M
      (fun a=>positionShiftCochain (ZMod 2) (I→ZMod 2) N 1 t (coordinateSignLinear N (c a)))
      (fun a=>coordinateSignLinear N (c a))
      (fun a=>shiftedSignCoordinatePrimitive N (c a) t))

theorem shiftedSignFamilyPrimitive_coboundary (N M : ℕ) (c : Fin (M+1)→I→ZMod 2)
    (t : Fin (N+1)→I→ZMod 2) :
    joinCoboundary (ZMod 2) (I→ZMod 2) N M (shiftedSignFamilyPrimitive N M c t) =
      positionShiftCochain (ZMod 2) (I→ZMod 2) N (M+1) t
        (coordinateSignCochain (M+1) N c) - coordinateSignCochain (M+1) N c := by
  rw [shiftedSignFamilyPrimitive,joinCoboundary_degreeEquiv,
    uniformCupFamilyPrimitive_coboundary (ZMod 2) (I→ZMod 2) N 0 M _ _ _
      (fun a=>shiftedSignCoordinatePrimitive_coboundary N (c a) t)
      (fun a=>by rw [←positionShiftCochain_coboundary,coordinateSignLinear_closed,map_zero])
      (fun a=>coordinateSignLinear_closed N (c a))]
  rw [coordinateSignCochain_eq_uniformCupFamily,positionShiftCochain_degreeEquiv,
    positionShiftCochain_uniformCupFamily]
  apply Subtype.ext
  funext σ
  simp only [cochainDegreeEquiv_apply,map_sub,Submodule.coe_sub,Pi.sub_apply]
  rfl

end AsymptoticSierksma
