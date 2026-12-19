module
public import AsymptoticSierksma.AffineDiskCharacterCover

/-! Exact transport, common-star criteria, and one simultaneous mesh threshold
for the moving-character and fixed-sign cover. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def affinePartialTranslate (p k : ℕ) [NeZero p] (F J : Type*) [Fintype F]
    (t : Fin k → ZMod p) (v : AffinePartialTarget p k F J) : AffinePartialTarget p k F J :=
  ⟨fun c j => match c with
    | Sum.inl c => v.val (Sum.inl (c-t)) j
    | Sum.inr f => v.val (Sum.inr f) j, by
    constructor
    · intro j
      have hs := Equiv.sum_comp (Equiv.addRight (-t)) (fun c => v.val (Sum.inl c) j)
      have hv := v.property.1 j
      simp only [Fintype.sum_sum_type] at hv ⊢
      rw [show (∑ c, v.val (Sum.inl (c-t)) j) = ∑ c, v.val (Sum.inl c) j from
        (by simpa only [Equiv.coe_addRight,sub_eq_add_neg] using hs)]
      exact hv
    · intro hz
      apply v.property.2
      funext c j
      cases c with
      | inl c =>
        have he := congrFun (congrFun hz (Sum.inl (c+t))) j
        simpa only [add_sub_cancel_right,Pi.zero_apply] using he
      | inr f => exact congrFun (congrFun hz (Sum.inr f)) j⟩

section
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

def affineMovingCharacter (j : J × CharacterIndex (2*a+1) k a) :
    (Fin k → ZMod (2*a+1)) →+ ZMod (2*a+1) :=
  vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)

theorem affineMovingProjection_translate (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v) =
      ZMod.stdAddChar (-(affineMovingCharacter a k J j t)) * affineMovingProjection a k F J j v := by
  simpa only [affineMovingProjection,affinePartialTranslate,affineMovingCharacter] using
    characterProjection_translate (2*a+1) (affineMovingCharacter a k J j)
      (fun c => v.val (Sum.inl c) j.1) t

theorem affineMovingOpen_translate_iff (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affinePartialTranslate (2*a+1) k F J t v ∈ affineMovingOpen a k F J j ↔
      v ∈ affineMovingOpen a k F J j := by
  change affineMovingProjection a k F J j _ ≠ 0 ↔ _
  rw [affineMovingProjection_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero (2*a+1) _)

theorem affineMovingCircle_translate (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : affineMovingOpen a k F J j) :
    affineMovingCircle a k F J j
      ⟨affinePartialTranslate (2*a+1) k F J t v.val,
        (affineMovingOpen_translate_iff a k F J j t v.val).mpr v.property⟩ =
      ZMod.toCircle (-(affineMovingCharacter a k J j t)) * affineMovingCircle a k F J j v := by
  apply Circle.ext
  change affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v.val) /
    (‖affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v.val)‖ : ℂ) = _
  rw [affineMovingProjection_translate]
  exact congrArg (fun z : Circle => (z : ℂ))
    (normalizeComplex_mul (ZMod.toCircle (-(affineMovingCharacter a k J j t))) _ v.property
      (mul_ne_zero (stdAddChar_ne_zero (2*a+1) _) v.property))

theorem affineMovingPolygonOpen_translate (j : J × CharacterIndex (2*a+1) k a)
    (c : ZMod (2*a+1)) (t : Fin k → ZMod (2*a+1))
    (v : AffinePartialTarget (2*a+1) k F J) (hv : v ∈ affineMovingPolygonOpen a k F J j c) :
    affinePartialTranslate (2*a+1) k F J t v ∈
      affineMovingPolygonOpen a k F J j (c+affineMovingCharacter a k J j t) := by
  obtain ⟨w,hw,rfl⟩ := hv
  refine ⟨⟨affinePartialTranslate (2*a+1) k F J t w.val,
    (affineMovingOpen_translate_iff a k F J j t w.val).mpr w.property⟩,?_,rfl⟩
  change affineMovingCircle a k F J j _ ∈
    polygonStar (2*a+1) (-(c+affineMovingCharacter a k J j t))
  rw [affineMovingCircle_translate]
  have h := polygonStar_rotate (2*a+1) (-(affineMovingCharacter a k J j t)) (-c)
    (affineMovingCircle a k F J j w) hw
  simpa only [neg_add_rev] using h

@[simp]
theorem affineFixedSignOpen_translate_iff (j : J × F) (s : Bool)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affinePartialTranslate (2*a+1) k F J t v ∈ affineFixedSignOpen a k F J j s ↔
      v ∈ affineFixedSignOpen a k F J j s := by
  cases s <;> rfl

/-- Every set of moving labels sharing one target point is an actual polygon
face, so the local degree-two cochain vanishes after the usual subdivision. -/
theorem affineMovingPolygonOpen_common_face (j : J × CharacterIndex (2*a+1) k a)
    (s : Finset (ZMod (2*a+1))) (hs : s.Nonempty)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hv : ∀ c ∈ s, v ∈ affineMovingPolygonOpen a k F J j c) :
    s ∈ polygonComplex (2*a+1) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨w,_,hw⟩ := hv c hc
  have hnonzero : v ∈ affineMovingOpen a k F J j := hw ▸ w.property
  apply polygonComplex_face_of_common_neg_star (2*a+1) s ⟨c,hc⟩
    (affineMovingCircle a k F J j ⟨v,hnonzero⟩)
  intro e he
  obtain ⟨u,hu,huv⟩ := hv e he
  have hueq : u = ⟨v,hnonzero⟩ := Subtype.ext huv
  simpa only [Set.mem_preimage,hueq] using hu

/-- Opposite fixed signs are disjoint; their common-star target is a point. -/
theorem affineFixedSignOpen_common_eq (j : J × F) (b c : Bool)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hb : v ∈ affineFixedSignOpen a k F J j b)
    (hc : v ∈ affineFixedSignOpen a k F J j c) : b = c := by
  cases b <;> cases c <;> try rfl
  all_goals simp only [affineFixedSignOpen,Set.mem_setOf_eq,Bool.false_eq_true,ite_false,ite_true] at hb hc
  all_goals linarith

/-- Every continuous nonzero section, including each shifted or collared test
section, inherits the proved finite open cover of the actual target. -/
theorem affinePartialCharts_pullback_cover {X : Type*}
    (A : X → AffinePartialTarget (2*a+1) k F J) :
    (⋃ s, A ⁻¹' affinePartialChart a k F J s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have h : A x ∈ ⋃ s, affinePartialChart a k F J s := by
    rw [affinePartialCharts_cover]
    trivial
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨s,hs⟩

/-- A single threshold controls all moving and fixed charts simultaneously. -/
theorem exists_affinePartialChart_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype J] (A : X → AffinePartialTarget (2*a+1) k F J) (hA : Continuous A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Set X, S.Nonempty → Metric.diam S ≤ ε →
      ∃ s : AffinePartialChartIndex a k F J, S ⊆ A ⁻¹' affinePartialChart a k F J s :=
  CompactSpace.lebesgue_number_lemma _
    (fun s => (isOpen_affinePartialChart a k F J s).preimage hA)
    (affinePartialCharts_pullback_cover a k F J A)

/-- The inward coordinate on a cube side receives the same literal zero/one
label as that side; any positive radial scaling preserves it. -/
theorem affineFixedSignOpen_of_inward_coordinate (j : J × F) (b : Bool)
    (v : AffinePartialTarget (2*a+1) k F J) (κ : ℝ) (hκ : 0 < κ)
    (hv : v.val (Sum.inr j.2) j.1 = if b then -κ else κ) :
    v ∈ affineFixedSignOpen a k F J j b := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv
  · change 0 < v.val (Sum.inr j.2) j.1
    rwa [hv]
  · change v.val (Sum.inr j.2) j.1 < 0
    rw [hv]
    linarith

/-- Every selected moving component vanishes on the fixed subspace itself. -/
theorem affineMovingProjection_zero_of_fixed (j : J × CharacterIndex (2*a+1) k a)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hv : ∀ c e : Fin k → ZMod (2*a+1), v.val (Sum.inl c) j.1 = v.val (Sum.inl e) j.1) :
    affineMovingProjection a k F J j v = 0 := by
  have hc : -(characterVector (2*a+1) k a j.2) ≠ 0 :=
    neg_ne_zero.mpr (characterVector_ne_zero (2*a+1) k a (by omega) j.2)
  unfold affineMovingProjection
  rw [characterProjection_eq_fourier]
  unfold characterFourier
  simp_rw [hv _ 0]
  rw [← Finset.mul_sum,sum_vectorCharacter,if_neg hc,mul_zero]

end
end AsymptoticSierksma
