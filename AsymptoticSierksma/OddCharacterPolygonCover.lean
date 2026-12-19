module
public import AsymptoticSierksma.CharacterComponentCover
public import AsymptoticSierksma.PrimeSourceAction
public import AsymptoticSierksma.PolygonCircle

/-!
# The actual combined character and polygon-star cover

The nonzero character charts cover the compact zero-free realization by
proved Fourier injectivity. Pulling back the finite polygon stars gives one
finite open cover suitable for a single global barycentric refinement.
The star indexed by c uses the inverse circle label −c, matching the inverse
character rotation and the manuscript's positive character cochain label.
-/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Our regular color action agrees with ordinary right translation. -/
theorem colorTranslationPerm_eq_addRight {C : Type*} [AddCommGroup C] (t : C) :
    colorTranslationPerm C t=Equiv.addRight t := by
  ext c
  exact add_comm t c

variable (a m : ℕ) [Fact (2*a+1).Prime] (I D : Type*)
  [Fintype I] [Nonempty I]

/-- The character of a selected block/plane factor. -/
def oddPolygonCharacter (j : Option D × CharacterIndex (2*a+1) m a) :
    (Fin m → ZMod (2*a+1)) →+ ZMod (2*a+1) :=
  vectorLinearCharacter (2*a+1) m (characterVector (2*a+1) m a j.2)

theorem oddCharacterOpen_smul_iff (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z}) :
    g • z∈oddCharacterOpen a m I D f j ↔ z∈oddCharacterOpen a m I D f j := by
  change permuteZeroFreePoint I (Fin m → ZMod (2*a+1)) D f
    (colorTranslationPerm _ g.toAdd) z∈_ ↔ _
  rw [colorTranslationPerm_eq_addRight]
  exact oddCharacterOpen_translate_iff a m I D f j g.toAdd z

/-- The actual local circle map transforms by the inverse selected character. -/
theorem oddLocalCharacterCircleMap_smul (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : oddCharacterOpen a m I D f j) :
    oddLocalCharacterCircleMap a m I D f j
      ⟨g • z.val,(oddCharacterOpen_smul_iff a m I D f j g z.val).mpr z.property⟩ =
    ZMod.toCircle (-(oddPolygonCharacter a m D j g.toAdd)) *
      oddLocalCharacterCircleMap a m I D f j z := by
  apply Circle.ext
  change geometricCharacterComponent (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1
      (permuteDeletedJoin I (Fin m → ZMod (2*a+1)) (colorTranslationPerm _ g.toAdd) z.val.val) /
    (‖geometricCharacterComponent (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1
      (permuteDeletedJoin I (Fin m → ZMod (2*a+1)) (colorTranslationPerm _ g.toAdd) z.val.val)‖ : ℂ) = _
  rw [colorTranslationPerm_eq_addRight]
  exact congrArg (fun w : Circle => (w : ℂ))
    (localCharacterCircleMap_translate (2*a+1) I (Fin m → ZMod (2*a+1)) D f
      (oddPolygonCharacter a m D j) j.1 g.toAdd ⟨z.val.val,z.property⟩)

/-- One member of the combined finite open cover, indexed by an actual
character factor and an inverse polygon-star label. -/
def oddCharacterPolygonOpen (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1)) :
    Set {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z} :=
  Subtype.val '' ((oddLocalCharacterCircleMap a m I D f j) ⁻¹' polygonStar (2*a+1) (-c))

theorem isOpen_oddCharacterPolygonOpen (f : RealSimplex I → D → ℝ) (hf : Continuous f)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1)) :
    IsOpen (oddCharacterPolygonOpen a m I D f j c) :=
  (isOpen_oddCharacterOpen a m I D f hf j).isOpenMap_subtype_val _
    ((isOpen_polygonStar (2*a+1) (-c)).preimage
      (continuous_oddLocalCharacterCircleMap a m I D f hf j))

/-- These explicit combined opens cover every actual zero-free point. -/
theorem oddCharacterPolygonOpens_cover (f : RealSimplex I → D → ℝ) :
    (⋃ jc : (Option D × CharacterIndex (2*a+1) m a) × ZMod (2*a+1),
      oddCharacterPolygonOpen a m I D f jc.1 jc.2)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : z∈⋃j,oddCharacterOpen a m I D f j := by rw [oddCharacterOpens_cover]; trivial
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
  obtain ⟨c,hc⟩ := polygonStar_covers (2*a+1) (oddLocalCharacterCircleMap a m I D f j ⟨z,hj⟩)
  refine Set.mem_iUnion.mpr ⟨(j,-c),?_⟩
  refine ⟨⟨z,hj⟩,?_,rfl⟩
  change oddLocalCharacterCircleMap a m I D f j ⟨z,hj⟩ ∈ polygonStar (2*a+1) (-(-c))
  simpa only [neg_neg] using hc

/-- Translation transports a combined star by the positive character label,
despite the inverse scalar rotation of the actual geometric target. -/
theorem oddCharacterPolygonOpen_smul (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a) (c : ZMod (2*a+1))
    (g : Multiplicative (Fin m → ZMod (2*a+1)))
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z})
    (hz : z∈oddCharacterPolygonOpen a m I D f j c) :
    g • z∈oddCharacterPolygonOpen a m I D f j (c+oddPolygonCharacter a m D j g.toAdd) := by
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨⟨g • w.val,(oddCharacterOpen_smul_iff a m I D f j g w.val).mpr w.property⟩,?_,rfl⟩
  change oddLocalCharacterCircleMap a m I D f j
    ⟨g • w.val,(oddCharacterOpen_smul_iff a m I D f j g w.val).mpr w.property⟩ ∈
      polygonStar (2*a+1) (-(c+oddPolygonCharacter a m D j g.toAdd))
  rw [oddLocalCharacterCircleMap_smul]
  have h := polygonStar_rotate (2*a+1) (-(oddPolygonCharacter a m D j g.toAdd)) (-c)
    (oddLocalCharacterCircleMap a m I D f j w) hw
  simpa only [neg_add_rev] using h

end AsymptoticSierksma
