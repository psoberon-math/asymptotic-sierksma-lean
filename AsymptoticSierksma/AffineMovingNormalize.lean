module
public import AsymptoticSierksma.AffineMovingCharacters
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Normalize the actual moving character product back to the winding
cochain, subtracting the explicit least-lift comparison before dividing by
its proved nonzero character coefficient. -/
def affineMovingNormalizedPrimitive {J V:Type*} (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (b:V→ZMod p)
    (label:Fin M→V→ZMod p) (P:List V→ZMod p) : List V→ZMod p :=
  fun l=>(affineMovingCharacterUnit p a M e)⁻¹ *
    (P l-affineMovingCharacterPrimitive p a M e b label l)

theorem affineMovingNormalizedPrimitive_eval {J V:Type*} (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (b:V→ZMod p)
    (label:Fin M→V→ZMod p) (P:List V→ZMod p) (z:OrderedListChain V) :
    evalListCochain (affineMovingNormalizedPrimitive p a M e b label P) z=
      (affineMovingCharacterUnit p a M e)⁻¹ *
        (evalListCochain P z-evalListCochain (affineMovingCharacterPrimitive p a M e b label) z) := by
  have he : evalListCochain (affineMovingNormalizedPrimitive p a M e b label P)=
      (affineMovingCharacterUnit p a M e)⁻¹ •
        (evalListCochain P-evalListCochain (affineMovingCharacterPrimitive p a M e b label)) := by
    ext l
    simp [Finsupp.lsingle_apply,affineMovingNormalizedPrimitive]
  exact congrArg (fun f:OrderedListChain V→ₗ[ℤ]ZMod p=>f z) he

/-- A primitive of the actual moving product on a chosen cell yields the
literal winding primitive on that cell. No cohomology comparison is assumed. -/
theorem affineMovingNormalizedPrimitive_boundary {J V:Type*}
    (p a M:ℕ) [Fact p.Prime] (ha:a<p) (e:Fin M≃J×CharacterIndex p 1 a)
    (b:V→ZMod p) (label:Fin M→V→ZMod p) (P:List V→ZMod p) (l:List V)
    (hP:evalListCochain P (orderedListBoundaryWord l)=
      uniformListCup 1 M (fun j=>carryTupleFactor p (label j)) l) :
    evalListCochain (affineMovingNormalizedPrimitive p a M e b label P)
      (orderedListBoundaryWord l)=listCarryCochain p M b l := by
  rw [affineMovingNormalizedPrimitive_eval,affineMovingCharacterPrimitive_coboundary,hP]
  have hunit:=affineMovingCharacterUnit_ne_zero p a M ha e
  field_simp
  ring

/-- Normalization preserves invariance on every cell on which the given
moving-product primitive is invariant. -/
theorem affineMovingNormalizedPrimitive_invariant {G J V:Type*}
    [Group G] [MulAction G V] (p a M:ℕ) [Fact p.Prime]
    (e:Fin M≃J×CharacterIndex p 1 a) (χ:G→ZMod p)
    (b:V→ZMod p) (label:Fin M→V→ZMod p) (P:List V→ZMod p)
    (hb:∀g v,b (g • v)=b v+χ g)
    (hlabel:∀j g v,label j (g • v)=label j v+
      vectorLinearCharacter p 1 (characterVector p 1 a (e j).2) (fun _=>χ g))
    (g:G) (l:List V) (hP:P (l.map (g • ·))=P l) :
    affineMovingNormalizedPrimitive p a M e b label P (l.map (g • ·))=
      affineMovingNormalizedPrimitive p a M e b label P l := by
  unfold affineMovingNormalizedPrimitive
  rw [hP,affineMovingCharacterPrimitive_invariant p a M e χ b label hb hlabel g l]

end AsymptoticSierksma
