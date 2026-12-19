module
public import AsymptoticSierksma.CharacterComponentCover
public import AsymptoticSierksma.PolygonCircle

/-! A concrete finite character/sign cover of the actual partially moving
reduced color target. The cyclic affine construction is the specialization
`k=1`; no Fourier decomposition or nonvanishing cover is assumed. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

abbrev AffinePartialColors (p k : ℕ) (F : Type*) := (Fin k → ZMod p) ⊕ F

/-- Actual nonzero reduced arrays: moving regular colors together with fixed
colors, with one zero-sum equation per real coordinate block. -/
abbrev AffinePartialTarget (p k : ℕ) [NeZero p] (F J : Type*) [Fintype F] :=
  {v : AffinePartialColors p k F → J → ℝ // (∀ j, ∑ c, v c j = 0) ∧ v ≠ 0}

section
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

def affineMovingProjection (j : J × CharacterIndex (2*a+1) k a)
    (v : AffinePartialTarget (2*a+1) k F J) : ℂ :=
  characterProjection (2*a+1)
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2))
    (fun c => v.val (Sum.inl c) j.1)

@[fun_prop]
theorem continuous_affineMovingProjection (j : J × CharacterIndex (2*a+1) k a) :
    Continuous (affineMovingProjection a k F J j) := by
  apply (continuous_characterProjection (2*a+1) _).comp
  apply continuous_pi
  intro c
  exact (continuous_apply j.1).comp ((continuous_apply (Sum.inl c)).comp continuous_subtype_val)

/-- Fixed coordinates and exactly one plane from each inverse-character pair
detect every point of the actual reduced target. -/
theorem affinePartialTarget_detect (v : AffinePartialTarget (2*a+1) k F J) :
    (∃ j : J × F, v.val (Sum.inr j.2) j.1 ≠ 0) ∨
      ∃ j : J × CharacterIndex (2*a+1) k a, affineMovingProjection a k F J j v ≠ 0 := by
  classical
  by_cases hfixed : ∃ j : J × F, v.val (Sum.inr j.2) j.1 ≠ 0
  · exact Or.inl hfixed
  right
  have hfix (f : F) (j : J) : v.val (Sum.inr f) j = 0 := by
    by_contra h
    exact hfixed ⟨(j,f),h⟩
  have hmean (j : J) : ∑ c : Fin k → ZMod (2*a+1), v.val (Sum.inl c) j = 0 := by
    have h := v.property.1 j
    simpa only [Fintype.sum_sum_type,hfix,Finset.sum_const_zero,add_zero] using h
  obtain ⟨j,hj⟩ : ∃ j : J, (fun c : Fin k → ZMod (2*a+1) => v.val (Sum.inl c) j) ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply v.property.2
    funext c j
    cases c with
    | inl c => exact congrFun (hn j) c
    | inr f => exact hfix f j
  obtain ⟨u,hu⟩ := exists_half_characterFourier_ne_zero a k
    (fun c => v.val (Sum.inl c) j) (hmean j) hj
  refine ⟨(j,u),?_⟩
  unfold affineMovingProjection
  rw [characterProjection_eq_fourier,characterFourier_neg]
  exact star_ne_zero.mpr hu

def affineMovingOpen (j : J × CharacterIndex (2*a+1) k a) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  {v | affineMovingProjection a k F J j v ≠ 0}

theorem isOpen_affineMovingOpen (j : J × CharacterIndex (2*a+1) k a) :
    IsOpen (affineMovingOpen a k F J j) :=
  isOpen_ne_fun (continuous_affineMovingProjection a k F J j) continuous_const

def affineMovingCircle (j : J × CharacterIndex (2*a+1) k a) :
    affineMovingOpen a k F J j → Circle := fun v =>
  normalizeComplex (affineMovingProjection a k F J j v.val) v.property

theorem continuous_affineMovingCircle (j : J × CharacterIndex (2*a+1) k a) :
    Continuous (affineMovingCircle a k F J j) :=
  continuous_normalizeComplex.comp
    (((continuous_affineMovingProjection a k F J j).comp continuous_subtype_val).subtype_mk
      (fun v => v.property))

/-- The inverse polygon-star convention matches the positive character labels
of the rooted carry cocycle. -/
def affineMovingPolygonOpen (j : J × CharacterIndex (2*a+1) k a) (c : ZMod (2*a+1)) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  Subtype.val '' ((affineMovingCircle a k F J j) ⁻¹' polygonStar (2*a+1) (-c))

theorem isOpen_affineMovingPolygonOpen (j : J × CharacterIndex (2*a+1) k a)
    (c : ZMod (2*a+1)) : IsOpen (affineMovingPolygonOpen a k F J j c) :=
  (isOpen_affineMovingOpen a k F J j).isOpenMap_subtype_val _
    ((isOpen_polygonStar (2*a+1) (-c)).preimage (continuous_affineMovingCircle a k F J j))

/-- Fixed-coordinate side labels: one means negative, zero means positive.
Thus the inward vector on a cube face has exactly that face's zero/one label. -/
def affineFixedSignOpen (j : J × F) (s : Bool) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  if s then {v | v.val (Sum.inr j.2) j.1 < 0} else {v | 0 < v.val (Sum.inr j.2) j.1}

theorem isOpen_affineFixedSignOpen (j : J × F) (s : Bool) :
    IsOpen (affineFixedSignOpen a k F J j s) := by
  have hc : Continuous (fun v : AffinePartialTarget (2*a+1) k F J =>
      v.val (Sum.inr j.2) j.1) :=
    (continuous_apply j.1).comp ((continuous_apply (Sum.inr j.2)).comp continuous_subtype_val)
  cases s
  · exact isOpen_lt continuous_const hc
  · exact isOpen_lt hc continuous_const

abbrev AffinePartialChartIndex :=
  ((J × CharacterIndex (2*a+1) k a) × ZMod (2*a+1)) ⊕ ((J × F) × Bool)

def affinePartialChart (s : AffinePartialChartIndex a k F J) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  match s with
  | Sum.inl (j,c) => affineMovingPolygonOpen a k F J j c
  | Sum.inr (j,s) => affineFixedSignOpen a k F J j s

theorem isOpen_affinePartialChart (s : AffinePartialChartIndex a k F J) :
    IsOpen (affinePartialChart a k F J s) := by
  cases s with
  | inl s => exact isOpen_affineMovingPolygonOpen a k F J s.1 s.2
  | inr s => exact isOpen_affineFixedSignOpen a k F J s.1 s.2

/-- The concrete moving-circle and fixed-sign opens cover the entire nonzero
target, without any hypothesis about a chosen section or its zero set. -/
theorem affinePartialCharts_cover :
    (⋃ s, affinePartialChart a k F J s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  rcases affinePartialTarget_detect a k F J v with ⟨j,hj⟩ | ⟨j,hj⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · exact Set.mem_iUnion.mpr ⟨.inr (j,true),h⟩
    · exact Set.mem_iUnion.mpr ⟨.inr (j,false),h⟩
  · obtain ⟨c,hc⟩ := polygonStar_covers (2*a+1) (affineMovingCircle a k F J j ⟨v,hj⟩)
    refine Set.mem_iUnion.mpr ⟨.inl (j,-c),⟨⟨v,hj⟩,?_,rfl⟩⟩
    change affineMovingCircle a k F J j ⟨v,hj⟩ ∈ polygonStar (2*a+1) (-(-c))
    simpa only [neg_neg] using hc

end
end AsymptoticSierksma
