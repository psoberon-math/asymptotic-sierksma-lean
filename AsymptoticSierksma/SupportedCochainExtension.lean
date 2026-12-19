module
public import AsymptoticSierksma.OrderedJoinComplex

/-! Extension from a genuine invariant subcomplex, followed by subtraction
of its primitive. The primitive is an explicit hypothesis in this finite
lemma; its geometric construction is a separate unfinished target. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable (F H : Type*) [Field F] [AddCommGroup H]
variable {N : ℕ} (P : (q : ℕ) → OrderedJoinFace N q H → Prop)
variable (htranslate : ∀ q σ t, P q (σ.translate t) ↔ P q σ)

/-- Extension by zero of a cochain on the actual invariant orbit faces of
a subcomplex. The only invariance condition is the genuine quotient action. -/
def extendOrbitCochain (q : ℕ) (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩) :
    OrderedJoinCochain F H N q := by
  classical
  refine ⟨fun σ => if h : P q σ then v ⟨σ,h⟩ else 0, ?_⟩
  intro σ t
  by_cases h : P q σ
  · simp only [dif_pos h, dif_pos ((htranslate q σ t).mpr h)]
    exact hv σ h t
  · simp only [dif_neg h, dif_neg (fun ht => h ((htranslate q σ t).mp ht))]

theorem extendOrbitCochain_on (q : ℕ)
    (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩)
    (σ : OrderedJoinFace N q H) (h : P q σ) :
    extendOrbitCochain F H P htranslate q v hv σ = v ⟨σ,h⟩ := by
  simp only [extendOrbitCochain, dif_pos h]

/-- A primitive on a downward-closed invariant subcomplex extends to an
actual global coboundary whose subtraction vanishes on that subcomplex. -/
theorem exists_supported_cochain_of_subcomplex_primitive
    (hdelete : ∀ q σ i, P (q+1) σ → P q (σ.delete i))
    (q : ℕ) (reference : OrderedJoinCochain F H N (q+1))
    (v : {σ : OrderedJoinFace N q H // P q σ} → F)
    (hv : ∀ σ h t, v ⟨σ.translate t, (htranslate q σ t).mpr h⟩ = v ⟨σ,h⟩)
    (hprimitive : ∀ σ (h : P (q+1) σ),
      reference σ = ∑ i : Fin (q+2), (-1 : F)^i.val * v ⟨σ.delete i,hdelete q σ i h⟩) :
    ∃ (u : OrderedJoinCochain F H N (q+1)) (w : OrderedJoinCochain F H N q),
      u = reference - joinCoboundary F H N q w ∧
      ∀ σ, P (q+1) σ → u σ = 0 := by
  let w := extendOrbitCochain F H P htranslate q v hv
  refine ⟨reference - joinCoboundary F H N q w, w, rfl, ?_⟩
  intro σ hσ
  change reference σ - joinCoboundaryRaw F H w σ = 0
  rw [hprimitive σ hσ]
  apply sub_eq_zero.mpr
  unfold joinCoboundaryRaw
  apply Finset.sum_congr rfl
  intro i hi
  rw [show w (σ.delete i) = v ⟨σ.delete i,hdelete q σ i hσ⟩ from
    extendOrbitCochain_on F H P htranslate q v hv _ (hdelete q σ i hσ)]

end AsymptoticSierksma
