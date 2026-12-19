module

public import AsymptoticSierksma.BinaryCharacterChartSelectors
public import AsymptoticSierksma.LocalCharacterPrimitive
public import AsymptoticSierksma.SignTupleFactors
public import AsymptoticSierksma.UniformCupCarrierDescent
public import AsymptoticSierksma.IteratedCellChains

/-! Actual binary-character geometry supplies a primitive of the full Euler
cup family on the original zero-free complex. The construction uses the
proved finite sign-chart cover, local vertex corrections, the relative cup
product, and a single equivariant subdivision homotopy. -/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
set_option maxHeartbeats 1000000

/-- For any ordering of the binary character factors, their actual cup product
is an invariant coboundary on the zero-free complex of a continuous map. -/
theorem exists_zeroFree_binary_character_list_primitive
    (k : ℕ) [NeZero k] (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]
    (n : ℕ) (e : Fin (n+1) ≃ Option D × CharacterIndex 2 k 1)
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × (Fin k → ZMod 2)) → ZMod 2,
      (∀ (g : Multiplicative (Fin k → ZMod 2)) l,
        l.length=n+1 → IsOrderedComplexWord (zeroFreeComplex I (Fin k → ZMod 2) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l,l.length=n+2 → IsOrderedComplexWord (zeroFreeComplex I (Fin k → ZMod 2) f) l →
        evalListCochain φ (orderedListBoundaryWord l)=
          uniformListCup 0 (n+1)
            (fun j => signTupleEdge (fun v : I × (Fin k → ZMod 2) =>
              binarySignCharacter k D (e j) v.2)) l := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,q,hcover,hstable,hqeq,hq⟩ :=
    exists_binary_character_chart_selectors k I D f hf
  let K := zeroFreeEquivariantComplex I (Fin k → ZMod 2) D f
  let K' := (K.iterate r).geometry.complex
  let W := (K.iterate r).geometry.Vertex
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (Fin k → ZMod 2) D f (default,0)⟩
  let T : ℕ → OrderedListChain (I × (Fin k → ZMod 2)) →ₗ[ℤ] OrderedListChain W :=
    fun m => iteratedCellBarycentricChainMap K fallback m r
  obtain ⟨L,hLmem,hL⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I (Fin k → ZMod 2) D f r)
    (fun _ : W => (Set.univ : Set (I × (Fin k → ZMod 2))))
    (fun _ => Set.univ_nonempty) (fun _ _ _ _ => Set.mem_univ _)
  let χ : Fin (n+1) → Multiplicative (Fin k → ZMod 2) → ZMod 2 :=
    fun j g => binarySignCharacter k D (e j) g.toAdd
  let label : Fin (n+1) → W → ZMod 2 :=
    fun j v => binarySignCharacter k D (e j) (L v).2
  let localK : Fin (n+1) → PreAbstractSimplicialComplex W :=
    fun j => binarySignChartComplex k I D f r (e j)
  have hlabel : ∀j g v,label j (g • v)=label j v+χ j g := by
    intro j g v
    dsimp [label,χ]
    rw [hL]
    change binarySignCharacter k D (e j) (g.toAdd+(L v).2)=_
    rw [map_add,add_comm]
  have hlocal : ∀j,∃φ : List W → ZMod 2,
      (∀(g : Multiplicative (Fin k → ZMod 2)) l,l.length=1 →
        IsOrderedComplexWord (localK j) l → φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=2 → IsOrderedComplexWord (localK j) l →
        listSignCochain 1 (label j) l=evalListCochain φ (orderedListBoundaryWord l) := by
    intro j
    apply exists_local_binary_list_primitive (χ j) (localK j) (label j) (hlabel j) (q (e j))
    · intro s hs
      exact binarySignComplex_card_le _ (hq (e j) s hs)
    · exact hqeq (e j)
  choose localφ hlocalinv hlocalφ using hlocal
  obtain ⟨P,hPinv,hP⟩ := exists_relative_sign_product_primitive n K' localK
    (by
      intro j g s hs
      simpa only [Finset.smul_finset_def] using hstable (e j) g s hs)
    (by
      intro s hs
      obtain ⟨j,hj⟩ := hcover s hs
      exact ⟨e.symm j,by simpa [localK] using hj⟩)
    χ label hlabel localφ (by intro j l hl hc; exact (hlocalφ j l hl hc).symm) hlocalinv
  have hT : ∀m z,orderedListBoundary W (T (m+1) z)=
      T m (orderedListBoundary (I × (Fin k → ZMod 2)) z) := by
    intro m z
    exact iteratedCellBarycentricChainMap_boundary K fallback m r z
  have hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1 :=
    iteratedCellBarycentricChainMap_empty K fallback r 1
  have hTeq : ∀(g : Multiplicative (Fin k → ZMod 2)) m z,
      z∈orderedComplexChains K.geometry.complex m →
      orderedListChainMap (g • ·) (T m z)=T m (orderedListChainMap (g • ·) z) := by
    intro g m z hz
    exact iteratedCellBarycentricChainMap_equivariant K fallback m r z hz g
  let u : Fin (n+1) → TupleCochain (ZMod 2) (I × (Fin k → ZMod 2)) 1 :=
    fun j => signTupleEdge (fun v => binarySignCharacter k D (e j) v.2)
  have huinv : ∀j,TupleInvariant (Multiplicative (Fin k → ZMod 2)) (u j) := by
    intro j
    apply signTupleEdge_invariant (χ j)
    intro g v
    change binarySignCharacter k D (e j) (g.toAdd+v.2)=_
    rw [map_add,add_comm]
  have h := equivariant_uniformCup_list_primitive_of_subdivision (V:=I × (Fin k → ZMod 2))
    K.geometry.complex K' T hT hTaug hTeq L hL 0 (n+1) u
    (fun j => signTupleEdge_closed _) huinv
    (by
      intro z hz
      exact iteratedCellBarycentricChainMap_supported K fallback _ r z hz)
    P hPinv (by
      intro l hl hc
      have he : (fun j t => u j (fun i => L (t i))) = (fun j => signTupleEdge (label j)) := by
        funext j t
        rfl
      rw [he]
      exact hP l (by simpa only [Nat.zero_add,Nat.one_mul,Nat.add_assoc,Nat.reduceAdd] using hl) hc)
  simpa only [Nat.zero_add,Nat.one_mul,add_assoc,Nat.reduceAdd,u,K,zeroFreeEquivariantComplex,zeroFreeGeometricComplex] using h

end AsymptoticSierksma
