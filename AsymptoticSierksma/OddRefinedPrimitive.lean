module
public import AsymptoticSierksma.OddCharacterChartSelectors
public import AsymptoticSierksma.LocalCharacterPrimitive
public import AsymptoticSierksma.CarryTupleFactors
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
set_option maxHeartbeats 800000

/-- The actual Fourier chart cover supplies an invariant relative primitive
on a genuine refinement. All factors pull back through one equivariant map. -/
theorem exists_odd_refined_relative_primitive (a m n : ℕ)
    [Fact (2*a+1).Prime] [NeZero m] (ha : 0<a)
    (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]
    (e : Fin (n+1) ≃ Option D × CharacterIndex (2*a+1) m a)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ r, ∃ L : ((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.Vertex →
        I × (Fin m → ZMod (2*a+1)),
      ∃ P : List ((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.Vertex → ZMod (2*a+1),
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) v,L (g • v)=g • L v) ∧
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) l,P (l.map (g • ·))=P l) ∧
      ∀ l,l.length=2*n+3 →
        IsOrderedComplexWord ((zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f).iterate r).geometry.complex l →
        evalListCochain P (orderedListBoundaryWord l)=
          uniformListCup 1 (n+1) (fun j => carryTupleFactor (2*a+1)
            (fun v => oddPolygonCharacter a m D (e j) (L v).2)) l := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,q,hcover,hstable,hqeq,hq⟩ := exists_odd_character_chart_selectors a m I D f hf
  let K := zeroFreeEquivariantComplex I (Fin m → ZMod (2*a+1)) D f
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (Fin m → ZMod (2*a+1)) D f (default,0)⟩
  let sf := iteratedCellFallback K fallback r
  have hne := ((K.iterate r).geometry.complex.isRelLowerSet_faces sf.property).1
  letI : Nonempty (K.iterate r).geometry.Vertex := ⟨hne.choose⟩
  obtain ⟨L,hLmem,hL⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I (Fin m → ZMod (2*a+1)) D f r)
    (fun _ : (K.iterate r).geometry.Vertex => (Set.univ : Set (I × (Fin m → ZMod (2*a+1)))))
    (fun _ => Set.univ_nonempty) (fun _ _ _ _ => Set.mem_univ _)
  let Kj := fun j : Fin (n+1) => oddPolygonChartComplex a m I D f r (e j)
  have hKj : ∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) s,s∈Kj j →g • s∈Kj j := by
    intro j g s hs
    convert hstable (e j) g s hs using 1
  have hKfree : ∀j (g : Multiplicative (Fin m → ZMod (2*a+1))) s,s∈Kj j →g • s=s →g=1 := by
    intro j g s hs he
    apply K.iterate_face_free (zeroFreeEquivariant_face_free I (Fin m → ZMod (2*a+1)) D f) r g s _ he
    exact hs.1
  let label := fun j : Fin (n+1) => fun v : (K.iterate r).geometry.Vertex =>
    oddPolygonCharacter a m D (e j) (L v).2
  have hlabel : ∀ j (g : Multiplicative (Fin m → ZMod (2*a+1))) v,
      label j (g • v)=label j v+oddPolygonCharacter a m D (e j) g.toAdd := by
    intro j g v
    dsimp only [label]
    rw [hL]
    change oddPolygonCharacter a m D (e j) (g.toAdd+(L v).2)=_
    rw [map_add]
    exact add_comm _ _
  have hlocal : ∀ j : Fin (n+1), ∃φ : List (K.iterate r).geometry.Vertex → ZMod (2*a+1),
      (∀ (g : Multiplicative (Fin m → ZMod (2*a+1))) l,l.length=2 →
        IsOrderedComplexWord (Kj j) l →φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=3 →IsOrderedComplexWord (Kj j) l →
        listCarryCochain (2*a+1) 1 (label j) l=evalListCochain φ (orderedListBoundaryWord l) := by
    intro j
    exact exists_local_polygon_list_primitive (2*a+1) (by omega)
      (fun g => oddPolygonCharacter a m D (e j) g.toAdd) (Kj j) (hKj j) (hKfree j)
      (label j) (hlabel j) (q (e j)) (hq (e j)) (hqeq (e j))
  choose φ hφinv hφ using hlocal
  obtain ⟨P,hPinv,hP⟩ := exists_relative_carry_product_primitive (2*a+1) n
    (K.iterate r).geometry.complex Kj hKj (by
      intro s hs
      obtain ⟨j,hj⟩ := hcover s hs
      refine ⟨e.symm j,?_⟩
      simpa only [Kj,e.apply_symm_apply] using hj)
    (fun j g => oddPolygonCharacter a m D (e j) g.toAdd) label hlabel φ
    (fun j l hl hcell => (hφ j l hl hcell).symm) hφinv
  exact ⟨r,L,P,hL,hPinv,hP⟩
end AsymptoticSierksma
