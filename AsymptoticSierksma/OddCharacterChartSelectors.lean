module
public import AsymptoticSierksma.OddCharacterPolygonCover
public import AsymptoticSierksma.GeometricChartSelectors

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Translation on target labels through a genuine additive character. -/
def characterTranslationAction {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (χ : G →+ A) : MulAction (Multiplicative G) A where
  smul g c := c+χ g.toAdd
  one_smul c := by change c+χ 0=c; simp
  mul_smul g h c := by
    change c+χ (g.toAdd+h.toAdd) = (c+χ h.toAdd)+χ g.toAdd
    simp [map_add,add_assoc,add_comm,add_left_comm]

variable (a m : ℕ) [Fact (2*a+1).Prime] [NeZero m] (I D : Type*)
  [Fintype I] [Fintype D] [Nonempty I]

/-- The actual chart subcomplex selected by inverse polygon-star carriers. -/
def oddPolygonChartComplex (f : RealSimplex I → D → ℝ) (r : ℕ)
    (j : Option D × CharacterIndex (2*a+1) m a) :=
  zeroFreeChartComplex I (Fin m → ZMod (2*a+1)) D f
    (oddCharacterPolygonOpen a m I D f) r j

/-- A common point in the combined inverse-star opens gives one actual
polygon face; local chart membership is derived from that common point. -/
theorem oddCharacterPolygonOpen_nerve (f : RealSimplex I → D → ℝ)
    (j : Option D × CharacterIndex (2*a+1) m a)
    (s : Finset (ZMod (2*a+1))) (hs : s.Nonempty)
    (z : {z : DeletedJoin I (Fin m → ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin m → ZMod (2*a+1)) f z})
    (hz : ∀ c∈s,z∈oddCharacterPolygonOpen a m I D f j c) :
    s∈polygonComplex (2*a+1) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨w,hw,he⟩ := hz c hc
  have hchart : z∈oddCharacterOpen a m I D f j := he ▸ w.property
  apply polygonComplex_face_of_common_neg_star (2*a+1) s ⟨c,hc⟩
    (oddLocalCharacterCircleMap a m I D f j ⟨z,hchart⟩)
  intro t ht
  obtain ⟨y,hy,hey⟩ := hz t ht
  have heq : y=⟨z,hchart⟩ := Subtype.ext hey
  change oddLocalCharacterCircleMap a m I D f j y ∈ polygonStar (2*a+1) (-t) at hy
  simpa only [heq] using hy

/-- Every continuous original simplex map produces one actual finite
refinement covered by invariant character-chart subcomplexes, each with a
simplicial map to its finite character polygon. -/
theorem exists_odd_character_chart_selectors (f : RealSimplex I → D → ℝ)
    (hf : Continuous f) :
    ∃ r, ∃ q : (Option D × CharacterIndex (2*a+1) m a) →
        ((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.Vertex →
          ZMod (2*a+1),
      (∀ s∈((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.complex,
        ∃ j,s∈oddPolygonChartComplex a m I D f r j) ∧
      (∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) s,
        s∈oddPolygonChartComplex a m I D f r j →
          s.image (g • ·)∈oddPolygonChartComplex a m I D f r j) ∧
      (∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) v,
        q j (g • v)=q j v+oddPolygonCharacter a m D j g.toAdd) ∧
      ∀ j s,s∈oddPolygonChartComplex a m I D f r j →
        s.image (q j)∈polygonComplex (2*a+1) := by
  exact exists_zeroFree_chart_simplicial_cover I (Fin m → ZMod (2*a+1)) D f
    (fun j => characterTranslationAction (oddPolygonCharacter a m D j))
    (oddCharacterPolygonOpen a m I D f)
    (isOpen_oddCharacterPolygonOpen a m I D f hf)
    (oddCharacterPolygonOpens_cover a m I D f)
    (fun j g c z hz => oddCharacterPolygonOpen_smul a m I D f j c g z hz)
    (fun _ => polygonComplex (2*a+1))
    (oddCharacterPolygonOpen_nerve a m I D f)

end AsymptoticSierksma
