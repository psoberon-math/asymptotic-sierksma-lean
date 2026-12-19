module

public import AsymptoticSierksma.CharacterCarryCoordinates
public import AsymptoticSierksma.ProductPullbackNorm

/-! Every independent original-position shift of the full character reference
has the same actual staircase product class, by explicit edge and cup primitives. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

@[simp]
theorem OrderedJoinFace.positionShift_segment {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : Fin (N+1) → H) (a b : ℕ) (hab : a+b≤q) :
    (σ.positionShift t).segment a b hab = (σ.segment a b hab).positionShift t := rfl

theorem positionShiftCochain_orderedCup (F H : Type*) [Field F] [AddCommGroup H]
    {N r s : ℕ} (t : Fin (N+1) → H)
    (u : OrderedJoinCochain F H N r) (v : OrderedJoinCochain F H N s) :
    positionShiftCochain F H N (r+s) t (orderedCup F H u v) =
      orderedCup F H (positionShiftCochain F H N r t u) (positionShiftCochain F H N s t v) := rfl

/-- Independent position shifts act on every actual ordered cup factor. -/
theorem positionShiftCochain_uniformCupFamily (F H : Type*) [Field F] [AddCommGroup H]
    (N e M : ℕ) (t : Fin (N+1) → H)
    (u : Fin M → OrderedJoinCochain F H N (e+1)) :
    positionShiftCochain F H N ((e+1)*M) t (uniformCupFamily F H N e M u) =
      uniformCupFamily F H N e M (fun a => positionShiftCochain F H N (e+1) t (u a)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [uniformCupFamily,positionShiftCochain_degreeEquiv,positionShiftCochain_orderedCup,ih]
    rfl

variable {I : Type*} [Fintype I]

/-- The character label after a completely arbitrary position-dependent
translation of the original color vectors. -/
def shiftedCharacterVertexLabel (p N : ℕ) [Fact p.Prime] (c : I → ZMod p)
    (t : Fin (N+1) → I → ZMod p) :
    EquivariantVertexLabel p N (I → ZMod p) (carryCharacter p c) :=
  ⟨fun i x => carryCharacter p c (x+t i), by
    intro i x g
    simp only [map_add]
    abel⟩

@[simp]
theorem positionShift_characterCarry (p N : ℕ) [Fact p.Prime] (c : I → ZMod p)
    (t : Fin (N+1) → I → ZMod p) :
    positionShiftCochain (ZMod p) (I → ZMod p) N 2 t (characterCarryCochain p N c) =
      vertexCarryCochain p N (I → ZMod p) (carryCharacter p c)
        (shiftedCharacterVertexLabel p N c t) := rfl

/-- Edge correction combining arbitrary position shifts and finite character linearity. -/
def shiftedCharacterCoordinatePrimitive (p N : ℕ) [Fact p.Prime] (c : I → ZMod p)
    (t : Fin (N+1) → I → ZMod p) : OrderedJoinCochain (ZMod p) (I → ZMod p) N 1 :=
  vertexCarryPrimitive p N (I → ZMod p) (carryCharacter p c)
    (characterVertexLabel p N c) (shiftedCharacterVertexLabel p N c t) +
      characterCoordinatePrimitive p N c

theorem shiftedCharacterCoordinatePrimitive_coboundary (p N : ℕ) [Fact p.Prime]
    (c : I → ZMod p) (t : Fin (N+1) → I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N 1 (shiftedCharacterCoordinatePrimitive p N c t) =
      positionShiftCochain (ZMod p) (I → ZMod p) N 2 t (characterCarryCochain p N c) -
        coordinateCarryLinear p N c := by
  rw [shiftedCharacterCoordinatePrimitive,map_add,
    ← vertexCarry_sub_eq_coboundary,characterCoordinatePrimitive_coboundary,
    positionShift_characterCarry]
  change (_-characterCarryCochain p N c)+(characterCarryCochain p N c-_) = _
  abel

/-- The simultaneous family transgression uses the same shift at each
original position for every character factor. -/
def shiftedCharacterFamilyPrimitive (p N M : ℕ) [Fact p.Prime]
    (c : Fin (M+1) → I → ZMod p) (t : Fin (N+1) → I → ZMod p) :
    OrderedJoinCochain (ZMod p) (I → ZMod p) N (2*M+1) :=
  uniformCupFamilyPrimitive (ZMod p) (I → ZMod p) N 1 M
    (fun a => positionShiftCochain (ZMod p) (I → ZMod p) N 2 t (characterCarryCochain p N (c a)))
    (fun a => coordinateCarryLinear p N (c a))
    (fun a => shiftedCharacterCoordinatePrimitive p N (c a) t)

variable [LinearOrder I]

/-- The shifted full character reference differs from the coordinate-linear
reference by the displayed genuine original cochain boundary, for every shift. -/
theorem shiftedCharacterFamilyPrimitive_coboundary (p N M : ℕ) [Fact p.Prime]
    (c : Fin (M+1) → I → ZMod p) (t : Fin (N+1) → I → ZMod p) :
    joinCoboundary (ZMod p) (I → ZMod p) N (2*M+1)
      (shiftedCharacterFamilyPrimitive p N M c t) =
    cochainDegreeEquiv (ZMod p) (I → ZMod p) N (by omega : 2*(M+1)=2*M+1+1)
      (positionShiftCochain (ZMod p) (I → ZMod p) N (2*(M+1)) t
          (characterCarryFamily p N (M+1) c) - coordinateCarryCochain p (M+1) N c) := by
  rw [coordinateCarryCochain_eq_uniformCupFamily,characterCarryFamily,
    positionShiftCochain_uniformCupFamily]
  exact uniformCupFamilyPrimitive_coboundary (ZMod p) (I → ZMod p) N 1 M
    (fun a => positionShiftCochain (ZMod p) (I → ZMod p) N 2 t (characterCarryCochain p N (c a)))
    (fun a => coordinateCarryLinear p N (c a))
    (fun a => shiftedCharacterCoordinatePrimitive p N (c a) t)
    (fun a => shiftedCharacterCoordinatePrimitive_coboundary p N (c a) t)
    (fun a => by rw [positionShift_characterCarry]; exact vertexCarry_closed p N _ _ _)
    (fun a => coordinateCarryLinear_closed p N (c a))

/-- The same explicit boundary at the actual top degree of the original complex. -/
theorem shiftedCharacterFamily_top_difference (p N M : ℕ) [Fact p.Prime]
    (hN : N=2*(M+1)) (c : Fin (M+1) → I → ZMod p)
    (t : Fin (N+1) → I → ZMod p) :
    ∃ v : OrderedJoinCochain (ZMod p) (I → ZMod p) N (N-1),
      topCoboundary (ZMod p) (I → ZMod p) N (by omega) v =
        cochainDegreeEquiv (ZMod p) (I → ZMod p) N hN.symm
          (positionShiftCochain (ZMod p) (I → ZMod p) N (2*(M+1)) t
            (characterCarryFamily p N (M+1) c) - coordinateCarryCochain p (M+1) N c) := by
  subst N
  refine ⟨cochainDegreeEquiv (ZMod p) (I → ZMod p) (2*(M+1)) (by omega : 2*M+1=2*(M+1)-1)
    (shiftedCharacterFamilyPrimitive p (2*(M+1)) M c t),?_⟩
  simp only [topCoboundary,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [joinCoboundary_degreeEquiv,shiftedCharacterFamilyPrimitive_coboundary]
  apply Subtype.ext
  funext σ
  simp only [cochainDegreeEquiv_apply]
  rfl

/-- The full original character reference at the total degree selected by
its actual coordinate multiplicities. -/
def topCharacterReference (p M k : ℕ) [Fact p.Prime]
    (lead : Fin M → Fin k) (c : Fin M → Fin k → ZMod p) :
    OrderedJoinCochain (ZMod p) (Fin k → ZMod p)
      (∑i,pairedMultiplicity lead i) (∑i,pairedMultiplicity lead i) :=
  cochainDegreeEquiv (ZMod p) (Fin k → ZMod p) (∑i,pairedMultiplicity lead i)
    (sum_pairedMultiplicity lead).symm
    (characterCarryFamily p (∑i,pairedMultiplicity lead i) M c)

/-- Every arbitrary original-position shift of the full character reference
has the required actual product reference plus a genuine product coboundary. -/
theorem staircase_shifted_character_reference (p M k : ℕ) [Fact p.Prime]
    (lead : Fin (M+1) → Fin k) (c : Fin (M+1) → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0)
    (hn : ∀i,0<choiceMultiplicity lead i)
    (t : Fin ((∑i,pairedMultiplicity lead i)+1) → Fin k → ZMod p) :
    ∃ v : ∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin k) (pairedMultiplicity lead)
        (productDeficientDegree (Fin k) (pairedMultiplicity lead) i),
      staircaseProductPullback (ZMod p) (ZMod p) (pairedMultiplicity lead) (pairedMultiplicity lead)
        (positionShiftCochain (ZMod p) (Fin k → ZMod p)
          (∑i,pairedMultiplicity lead i) (∑i,pairedMultiplicity lead i) t
          (topCharacterReference p (M+1) k lead c)) =
        (∏a,c a (lead a)) • productCarryCochain p (choiceMultiplicity lead) +
          productTopCoboundary (ZMod p) (ZMod p) k (pairedMultiplicity lead)
            (fun i => Nat.mul_pos (by omega : 0<2) (hn i)) v := by
  let n := pairedMultiplicity lead
  have hN : 0<∑i,n i := by rw [sum_pairedMultiplicity];omega
  have hni : ∀i,0<n i := fun i => Nat.mul_pos (by omega : 0<2) (hn i)
  obtain ⟨v,hv⟩ := shiftedCharacterFamily_top_difference p (∑i,n i) M
    (sum_pairedMultiplicity lead) c t
  refine ⟨fun i => staircaseDeficientPullback n hni (ZMod p) i v,?_⟩
  have hsource : positionShiftCochain (ZMod p) (Fin k → ZMod p) (∑i,n i) (∑i,n i) t
      (topCharacterReference p (M+1) k lead c) =
      cochainDegreeEquiv (ZMod p) (Fin k → ZMod p) (∑i,n i)
        (sum_pairedMultiplicity lead).symm (coordinateCarryCochain p (M+1) (∑i,n i) c) +
      topCoboundary (ZMod p) (Fin k → ZMod p) (∑i,n i) hN v := by
    rw [topCharacterReference,positionShiftCochain_degreeEquiv]
    rw [map_sub] at hv
    exact (sub_eq_iff_eq_add.mp hv.symm).trans (add_comm _ _)
  rw [hsource,map_add,staircasePullback_coordinateCarry p (M+1) k lead c htri,
    staircaseProductPullback_eq_cochainPullback,
    staircaseCochainPullback_topCoboundary]

/-- Any cochain cohomologous to the full character reference has the same
product reference after every root-fixed independent original-position shift. -/
theorem staircase_shifted_cohomologous_character_reference (p M k : ℕ) [Fact p.Prime]
    (lead : Fin (M+1) → Fin k) (c : Fin (M+1) → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0) (hn : ∀i,0<choiceMultiplicity lead i)
    (A : OrderedJoinCochain (ZMod p) (Fin k → ZMod p)
      (∑i,pairedMultiplicity lead i) (∑i,pairedMultiplicity lead i))
    (b : OrderedJoinCochain (ZMod p) (Fin k → ZMod p)
      (∑i,pairedMultiplicity lead i) ((∑i,pairedMultiplicity lead i)-1))
    (hA : A=topCharacterReference p (M+1) k lead c +
      topCoboundary (ZMod p) (Fin k → ZMod p) (∑i,pairedMultiplicity lead i)
        (by rw [sum_pairedMultiplicity];omega) b)
    (t : Fin (∑i,pairedMultiplicity lead i) → Fin k → ZMod p) :
    ∃ v : ∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin k) (pairedMultiplicity lead)
        (productDeficientDegree (Fin k) (pairedMultiplicity lead) i),
      shiftedStaircaseProductCochain p (choiceMultiplicity lead) A t =
        (∏a,c a (lead a)) • productCarryCochain p (choiceMultiplicity lead) +
          productTopCoboundary (ZMod p) (ZMod p) k (pairedMultiplicity lead)
            (fun i => Nat.mul_pos (by omega : 0<2) (hn i)) v := by
  let n := pairedMultiplicity lead
  have hN : 0<∑i,n i := by rw [sum_pairedMultiplicity];omega
  have hni : ∀i,0<n i := fun i => Nat.mul_pos (by omega : 0<2) (hn i)
  let s : Fin ((∑i,n i)+1) → Fin k → ZMod p := Fin.cons 0 t
  obtain ⟨v,hv⟩ := staircase_shifted_character_reference p M k lead c htri hn s
  let w := positionShiftCochain (ZMod p) (Fin k → ZMod p) (∑i,n i) ((∑i,n i)-1) s b
  refine ⟨v+(fun i => staircaseDeficientPullback n hni (ZMod p) i w),?_⟩
  unfold shiftedStaircaseProductCochain
  rw [hA,map_add,map_add]
  change _ = _
  rw [hv,positionShiftCochain_topCoboundary,
    staircaseProductPullback_eq_cochainPullback,
    staircaseCochainPullback_topCoboundary (ZMod p) (ZMod p) k n hni hN w,map_add]
  abel

/-- The geometric partition count now needs only a supported representative
cohomologous to the explicit original character cup product. The complete
shifted product-cohomology bridge is proved by the preceding theorem. -/
theorem staircase_partition_count_from_character_reference (p M k : ℕ) [Fact p.Prime]
    (hp : 2<p) (lead : Fin (M+1) → Fin k) (c : Fin (M+1) → Fin k → ZMod p)
    (htri : ∀a i, lead a < i → c a i=0) (hn : ∀i,0<choiceMultiplicity lead i)
    (hc : ∀a,c a (lead a)≠0) {D : Type*}
    (f : RealSimplex (Fin ((∑i,pairedMultiplicity lead i)+1)) → D)
    (A : OrderedJoinCochain (ZMod p) (Fin k → ZMod p)
      (∑i,pairedMultiplicity lead i) (∑i,pairedMultiplicity lead i))
    (hsupport : ∀colors,A (OrderedJoinFace.top colors)≠0 →
      SuccessfulColoring (Fin ((∑i,pairedMultiplicity lead i)+1)) (Fin k → ZMod p) f colors)
    (b : OrderedJoinCochain (ZMod p) (Fin k → ZMod p)
      (∑i,pairedMultiplicity lead i) ((∑i,pairedMultiplicity lead i)-1))
    (hA : A=topCharacterReference p (M+1) k lead c +
      topCoboundary (ZMod p) (Fin k → ZMod p) (∑i,pairedMultiplicity lead i)
        (by rw [sum_pairedMultiplicity];omega) b) :
    (p^k)^(∑i,pairedMultiplicity lead i) ≤
      4^(∑i,pairedMultiplicity lead i) * Nat.multinomial Finset.univ (pairedMultiplicity lead) *
        Nat.factorial (p^k-1) *
          (successfulColoringPartitions (0 : Fin ((∑i,pairedMultiplicity lead i)+1))
            (0 : Fin k → ZMod p)
            (SuccessfulColoring (Fin ((∑i,pairedMultiplicity lead i)+1)) (Fin k → ZMod p) f)).card := by
  exact staircase_partition_count_of_product_cohomology p k (choiceMultiplicity lead) hp hn
    f A hsupport (fun _ => ∏a,c a (lead a))
    (fun _ => Finset.prod_ne_zero_iff.mpr (fun a _ => hc a))
    (fun t => staircase_shifted_cohomologous_character_reference p M k lead c htri hn A b hA t)

end AsymptoticSierksma
