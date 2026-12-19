module
public import AsymptoticSierksma.OddRefinedPrimitive
public import AsymptoticSierksma.UniformCupCarrierDescent
public import AsymptoticSierksma.CharacterReferenceList

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
set_option maxHeartbeats 800000

/-- Actual finite chart geometry and signed subdivision make the full ordered
character product exact on the original zero-free complex. -/
theorem exists_zeroFree_odd_character_product_primitive (a m n : ℕ)
    [Fact (2*a+1).Prime] [NeZero m] (ha : 0<a)
    (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]
    (e : Fin (n+1) ≃ Option D × CharacterIndex (2*a+1) m a)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × (Fin m → ZMod (2*a+1))) → ZMod (2*a+1),
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) l,l.length=2*(n+1) →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l,l.length=2*(n+1)+1 →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        evalListCochain φ (orderedListBoundaryWord l)=
          uniformListCup 1 (n+1) (fun j => carryTupleFactor (2*a+1)
            (fun v : I × (Fin m → ZMod (2*a+1)) => oddPolygonCharacter a m D (e j) v.2)) l := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,L,P,hL,hPinv,hP⟩ := exists_odd_refined_relative_primitive a m n ha I D e f hf
  let K := zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (Fin m → ZMod (2*a+1)) D f (default,0)⟩
  let T := fun q => iteratedCellBarycentricChainMap K fallback q r
  let u := fun j => carryTupleFactor (2*a+1)
    (fun v : I × (Fin m → ZMod (2*a+1)) => oddPolygonCharacter a m D (e j) v.2)
  apply equivariant_uniformCup_list_primitive_of_subdivision (V:=I × (Fin m → ZMod (2*a+1)))
    K.geometry.complex (K.iterate r).geometry.complex T
    (fun q z => iteratedCellBarycentricChainMap_boundary K fallback q r z)
    (iteratedCellBarycentricChainMap_empty K fallback r 1)
    (fun g q z hz => iteratedCellBarycentricChainMap_equivariant K fallback q r z hz g)
    L hL 1 (n+1) u
    (fun j => carryTupleFactor_closed (2*a+1) _)
    (fun j => carryTupleFactor_invariant (2*a+1)
      (fun g : Multiplicative (Fin m → ZMod (2*a+1)) => oddPolygonCharacter a m D (e j) g.toAdd)
      _ (by
        intro g v
        change oddPolygonCharacter a m D (e j) (g.toAdd+v.2)=_
        rw [map_add]
        exact add_comm _ _))
    (fun z hz => iteratedCellBarycentricChainMap_supported K fallback _ r z hz)
    P hPinv
  intro l hl hcell
  exact hP l (by omega) hcell

/-- Positive family size may be supplied in its canonical cardinal form. -/
theorem exists_zeroFree_odd_character_product_primitive_of_pos (a m M : ℕ)
    [Fact (2*a+1).Prime] [NeZero m] (ha : 0<a) (hM : 0<M)
    (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]
    (e : Fin M ≃ Option D × CharacterIndex (2*a+1) m a)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × (Fin m → ZMod (2*a+1))) → ZMod (2*a+1),
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) l,l.length=2*M →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l,l.length=2*M+1 →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        evalListCochain φ (orderedListBoundaryWord l)=
          uniformListCup 1 M (fun j => carryTupleFactor (2*a+1)
            (fun v : I × (Fin m → ZMod (2*a+1)) => oddPolygonCharacter a m D (e j) v.2)) l := by
  cases M with
  | zero => omega
  | succ n => exact exists_zeroFree_odd_character_product_primitive a m n ha I D e f hf

/-- The canonical repeated inverse-pair family of the manuscript has an
actual invariant primitive on every original zero-free cell. -/
theorem exists_zeroFree_odd_reference_primitive (a m d : ℕ)
    [Fact (2*a+1).Prime] [NeZero m] (ha : 0<a)
    (I : Type*) [Fintype I] [Nonempty I]
    (f : RealSimplex I → Fin d → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × (Fin m → ZMod (2*a+1))) → ZMod (2*a+1),
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) l,
        l.length=2*oddCharacterLength (2*a+1) m d →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l,l.length=2*oddCharacterLength (2*a+1) m d+1 →
        IsOrderedComplexWord (zeroFreeComplex I (Fin m → ZMod (2*a+1)) f) l →
        evalListCochain φ (orderedListBoundaryWord l)=
          uniformListCup 1 (oddCharacterLength (2*a+1) m d) (fun j => carryTupleFactor (2*a+1)
            (fun v : I × (Fin m → ZMod (2*a+1)) =>
              carryCharacter (2*a+1) (oddOrderedCharacterVector (2*a+1) m d j) v.2)) l := by
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_odd_character_product_primitive_of_pos
    a m (oddCharacterLength (2*a+1) m d) ha
    (oddCharacterLength_pos (2*a+1) m d (by omega) (NeZero.pos m))
    I (Fin d) (oddCharacterOptionOrder a m d) f hf
  refine ⟨φ,hinv,?_⟩
  intro l hl hcell
  rw [hprimitive l hl hcell]
  congr 2
  funext j t
  unfold carryTupleFactor
  congr 1 <;>
    simp only [oddPolygonCharacter,oddCharacterOptionOrder_vector]
  all_goals rfl

end AsymptoticSierksma
