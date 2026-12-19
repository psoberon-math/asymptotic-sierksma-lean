module
public import AsymptoticSierksma.EquivariantStarApproximation
public import AsymptoticSierksma.EquivariantCarryDescent
public import AsymptoticSierksma.IteratedCellChains

/-!
# The actual geometric prime-case primitive

For every continuous map from the original labeled simplex, the carry cup
cochain restricts to an invariant coboundary on its actual zero-free complex.
The proof constructs the finite equivariant approximation, signed subdivision,
least-lift correction and cone homotopy; no supported-cochain or geometric
obstruction theorem is assumed.
-/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
set_option maxHeartbeats 500000
variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- A continuous simplex map supplies a genuine invariant primitive of the
carry cup class on all original zero-free cells. The degree is the exact
join-of-boundaries target dimension plus one. -/
theorem exists_zeroFree_carry_primitive (p k : ℕ) [Fact p.Prime]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ Φ : OrderedListChain (I × ZMod p) →ₗ[ℤ] ZMod p,
      (∀ (g : Multiplicative (ZMod p)) z,
        z∈orderedComplexChains (zeroFreeComplex I (ZMod p) f) (2*(k+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains (zeroFreeComplex I (ZMod p) f) (2*(k+1)+1) →
        evalListCochain (listCarryCochain p (k+1) Prod.snd) z =
          Φ (orderedListBoundary (I × ZMod p) z) := by
  classical
  letI : Inhabited I := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,a,hstar,haeq,ha⟩ :=
    exists_zeroFree_equivariant_simplicial_approximation I (ZMod p) D f hf
  let K := zeroFreeEquivariantComplex I (ZMod p) D f
  let fallback : BarycentricVertex K.geometry.complex :=
    ⟨{(default,0)},singleton_mem_zeroFreeComplex I (ZMod p) D f (default,0)⟩
  let T : ℕ → OrderedListChain (I × ZMod p) →ₗ[ℤ]
      OrderedListChain (K.iterate (r+1)).geometry.Vertex :=
    fun n => iteratedCellBarycentricChainMap K fallback n (r+1)
  have ha' : ∀ s ∈ (K.iterate r).geometry.complex,
      s.image a ∈ boundaryJoinComplex (Option D) (ZMod p) := by
    intro s hs
    convert ha s hs using 1
    congr 1
    ext v
    exact Subsingleton.elim _ _
  obtain ⟨label,hlabel⟩ := exists_prime_target_face_label p (Option D)
  let targetLabel : (K.iterate (r+1)).geometry.Vertex → ZMod p :=
    fun s => label (selectorFaceImage (K.iterate r).geometry.complex a ha' s)
  have htarget : ∀ (g : Multiplicative (ZMod p)) s,
      targetLabel (g • s)=targetLabel s+g.toAdd := by
    exact selectorFaceLabel_equivariant p (K.iterate r).geometry.complex
      (K.iterate r).face_stable a ha' haeq label hlabel
  obtain ⟨L,hLmem,hL⟩ := exists_equivariant_choice
    (zeroFreeEquivariant_vertex_free I (ZMod p) D f (r+1))
    (fun _ : (K.iterate (r+1)).geometry.Vertex => (Set.univ : Set (I × ZMod p)))
    (fun _ => Set.univ_nonempty) (fun _ _ _ _ => Set.mem_univ _)
  have hT : ∀ n z, orderedListBoundary (K.iterate (r+1)).geometry.Vertex (T (n+1) z)=
      T n (orderedListBoundary (I × ZMod p) z) := by
    intro n z
    exact iteratedCellBarycentricChainMap_boundary K fallback n (r+1) z
  have hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1 :=
    iteratedCellBarycentricChainMap_empty K fallback (r+1) 1
  have hTeq : ∀ (g : Multiplicative (ZMod p)) n z,
      z∈orderedComplexChains K.geometry.complex n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    exact iteratedCellBarycentricChainMap_equivariant K fallback n (r+1) z hz g
  have hzero : ∀ z, z∈orderedComplexChains K.geometry.complex (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0 := by
    intro z hz
    exact targetCarry_cellBarycentricChainMap_zero p (k+1) hdim
      (K.iterate r).geometry.complex (iteratedCellFallback K fallback r) a ha' label
      (iteratedCellBarycentricChainMap K fallback (2*(k+1)+1) r z)
      (iteratedCellBarycentricChainMap_supported K fallback (2*(k+1)+1) r z hz)
  have hsource : ∀ (g : Multiplicative (ZMod p)) (v : I × ZMod p),
      (g • v).2=v.2+g.toAdd := by
    intro g v
    exact add_comm _ _
  exact equivariant_carry_primitive_of_subdivision (V:=I × ZMod p) p k
    K.geometry.complex T hT hTaug hTeq L hL Prod.snd targetLabel hsource htarget hzero

/-- Turn the actual chain-linear primitive into an independently usable list
cochain without changing any of its boundary evaluations. -/
theorem exists_zeroFree_list_carry_primitive (p k : ℕ) [Fact p.Prime]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    ∃ φ : List (I × ZMod p) → ZMod p,
      (∀ (g : Multiplicative (ZMod p)) l,
        l.length=2*(k+1) → IsOrderedComplexWord (zeroFreeComplex I (ZMod p) f) l →
        φ (l.map (g • ·))=φ l) ∧
      ∀ l, l.length=2*(k+1)+1 → IsOrderedComplexWord (zeroFreeComplex I (ZMod p) f) l →
        listCarryCochain p (k+1) Prod.snd l =
          evalListCochain φ (orderedListBoundaryWord l) := by
  obtain ⟨Φ,hinv,hprimitive⟩ := exists_zeroFree_carry_primitive I D p k hdim f hf
  let φ := fun l => Φ (Finsupp.single l 1)
  have heval : evalListCochain φ=Φ := by
    ext l
    simp [φ,Finsupp.lsingle_apply]
  refine ⟨φ,?_,?_⟩
  · intro g l hl hcell
    simpa only [orderedListChainMap_single] using hinv g (Finsupp.single l 1)
      (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
  · intro l hl hcell
    have h := hprimitive (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
    simpa only [evalListCochain_single,one_smul,orderedListBoundary_single,heval] using h

end AsymptoticSierksma
