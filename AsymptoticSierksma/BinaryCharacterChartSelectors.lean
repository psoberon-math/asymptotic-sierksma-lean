module

public import AsymptoticSierksma.BinaryCharacterCover
public import AsymptoticSierksma.GeometricChartSelectors
@[expose] public section

noncomputable section
namespace AsymptoticSierksma
/-- Translation through a binary character on the two sign labels. -/
@[instance_reducible] def binaryCharacterTranslationAction {G:Type*} [AddCommGroup G]
    (χ:G→+ZMod 2) : MulAction (Multiplicative G) (ZMod 2) where
  smul g c := c+χ g.toAdd
  one_smul c := by change c+χ 0=c; simp
  mul_smul g h c := by
    change c+χ (g.toAdd+h.toAdd)=(c+χ h.toAdd)+χ g.toAdd
    simp [map_add,add_comm,add_left_comm]

variable (k : ℕ) [NeZero k] (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- The actual invariant chart complex cut out by binary sign-star carriers. -/
def binarySignChartComplex (f : RealSimplex I→D→ℝ) (r : ℕ)
    (j : Option D×CharacterIndex 2 k 1) :=
  zeroFreeChartComplex I (Fin k→ZMod 2) D f (binaryCharacterSignOpen k I D f) r j

/-- One genuine finite equivariant refinement is covered by the actual
binary character subcomplexes, each mapping to a zero-dimensional sign target. -/
theorem exists_binary_character_chart_selectors (f : RealSimplex I→D→ℝ)
    (hf : Continuous f) :
    ∃r,∃q : (Option D×CharacterIndex 2 k 1)→
        ((zeroFreeEquivariantComplex I (Fin k→ZMod 2) D f).iterate r).geometry.Vertex→ZMod 2,
      (∀s∈((zeroFreeEquivariantComplex I (Fin k→ZMod 2) D f).iterate r).geometry.complex,
        ∃j,s∈binarySignChartComplex k I D f r j) ∧
      (∀j (g:Multiplicative (Fin k→ZMod 2)) s,s∈binarySignChartComplex k I D f r j→
        s.image (g•·)∈binarySignChartComplex k I D f r j) ∧
      (∀j (g:Multiplicative (Fin k→ZMod 2)) v,q j (g•v)=q j v+binarySignCharacter k D j g.toAdd) ∧
      ∀j s,s∈binarySignChartComplex k I D f r j→s.image (q j)∈binarySignComplex := by
  exact exists_zeroFree_chart_simplicial_cover I (Fin k→ZMod 2) D f
    (fun j=>binaryCharacterTranslationAction (binarySignCharacter k D j))
    (binaryCharacterSignOpen k I D f)
    (isOpen_binaryCharacterSignOpen k I D f hf)
    (binaryCharacterSignOpens_cover k I D f)
    (fun j g c z hz=>binaryCharacterSignOpen_smul k I D f j c g z hz)
    (fun _=>binarySignComplex)
    (binarySignComplex_face_of_common_star k I D f)

end AsymptoticSierksma
