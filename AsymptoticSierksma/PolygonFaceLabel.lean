module
public import AsymptoticSierksma.SmallTargetCochains
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- An explicit label on each polygon vertex or edge: the finite-field
average of its vertices. Odd characteristic makes both possible denominators units. -/
def polygonFaceLabel (p : ℕ) [Fact p.Prime] (s : BarycentricVertex (polygonComplex p)) : ZMod p :=
  (∑x∈s.val,x)/(s.val.card : ZMod p)

theorem polygonFace_card_ne_zero (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (s : BarycentricVertex (polygonComplex p)) : (s.val.card : ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt s.property.1.card_pos
    (lt_of_le_of_lt (polygonComplex_card_le p s.val s.property) hp)

def polygonFaceTranslate (p : ℕ) [NeZero p] (j : ZMod p)
    (s : BarycentricVertex (polygonComplex p)) : BarycentricVertex (polygonComplex p) :=
  ⟨s.val.image (fun x=>j+x),polygonComplex_translate p s.val s.property j⟩

/-- This actual target label transforms by the standard additive character. -/
theorem polygonFaceLabel_translate (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (j : ZMod p) (s : BarycentricVertex (polygonComplex p)) :
    polygonFaceLabel p (polygonFaceTranslate p j s)=polygonFaceLabel p s+j := by
  have hinj : Function.Injective (fun x : ZMod p=>j+x) := fun x y h=>add_left_cancel h
  unfold polygonFaceLabel polygonFaceTranslate
  simp only [Finset.card_image_of_injective _ hinj,Finset.sum_image (fun x _ y _ h=>hinj h)]
  change (s.val.sum (fun x=>j+x))/(s.val.card : ZMod p)=_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hcard := polygonFace_card_ne_zero p hp s
  field_simp
  ring

/-- The pulled-back canonical polygon label is equivariant through an
arbitrary character whenever the actual image faces translate through it. -/
theorem polygonFaceLabel_comp_equivariant {G V : Type*} [Group G] [MulAction G V]
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (χ : G→ZMod p)
    (a : V→BarycentricVertex (polygonComplex p))
    (ha : ∀(g:G) v,a (g • v)=polygonFaceTranslate p (χ g) (a v)) :
    ∀(g:G) v,polygonFaceLabel p (a (g • v))=polygonFaceLabel p (a v)+χ g := by
  intro g v
  rw [ha,polygonFaceLabel_translate p hp]

end AsymptoticSierksma
