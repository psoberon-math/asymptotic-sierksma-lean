module

public import AsymptoticSierksma.CharacterPrimitiveDescent
public import AsymptoticSierksma.UniformListCupNaturality

/-! A single equivariant carrier homotopy descends an actual primitive of
an entire finite cup family from a common subdivision. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- An invariant primitive after an actual augmented equivariant subdivision
descends to the original complex for any globally closed invariant list cochain. -/
theorem equivariant_listCochain_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀n z,orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) n z,z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (n : ℕ) (u : List V → F)
    (huclosed : (evalListCochain u).comp (orderedListBoundary V)=0)
    (huinv : ∀(g : G) l,u (l.map (g • ·))=u l)
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀z,z∈orderedComplexChains K (n+1) →
      evalListCochain u (orderedListChainMap L (T (n+1) z)) =
        evalListCochain P (orderedListBoundary W (T (n+1) z))) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] F,
      (∀(g : G) z,z∈orderedComplexChains K n →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀z,z∈orderedComplexChains K (n+1) →
        evalListCochain u z=Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun q => (orderedListChainMap L).comp (T q)
  have hA : ∀q z,orderedListBoundary V (A (q+1) z)=A q (orderedListBoundary V z) := by
    intro q z
    change orderedListBoundary V (orderedListChainMap L (T (q+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by simp [A,hTaug]
  have hAeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (A q z)=A q (orderedListChainMap (g • ·) z) := by
    intro g q z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T q z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g q z hz]
    rfl
  have hueq : ∀(g : G) z,evalListCochain u (orderedListChainMap (g • ·) z)=evalListCochain u z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact huinv g l
  have hPeq : ∀(g : G) z,evalListCochain P (orderedListChainMap (g • ·) z)=evalListCochain P z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact hPinv g l
  refine ⟨carrierDescendedPrimitive A firstListAnchor T (evalListCochain u) (evalListCochain P) n,?_,?_⟩
  · intro g z hz
    exact carrierDescendedPrimitive_invariant_on_complex K A T (evalListCochain u)
      (evalListCochain P) (g • ·) (g • ·) (hAeq g) (hTeq g) (hueq g) (hPeq g) n z hz
  · intro z hz
    exact carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug T hT n
      (evalListCochain u) (evalListCochain P)
      (fun y => LinearMap.congr_fun huclosed y) z hz (hprimitive z hz)

/-- Uniform tuple cup products commute with any map of the vertices. -/
theorem uniformTupleCup_vertexMap {F V W : Type*} [Field F]
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1)) (L : W → V)
    (c : Fin ((e+1)*M+1) → W) :
    uniformTupleCup e M (fun j t => u j (fun i => L (t i))) c =
      uniformTupleCup e M u (fun i => L (c i)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [uniformTupleCup,ih]
    rfl

/-- This equality is on the whole list chain module, including repeated
vertices produced by last-vertex maps. -/
theorem uniformListCup_vertexMap {F V W : Type*} [Field F]
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1)) (L : W → V) (l : List W) :
    uniformListCup e M u (l.map L) =
      uniformListCup e M (fun j t => u j (fun i => L (t i))) l := by
  exact tupleListCochain_map _ _ _ L (fun c => (uniformTupleCup_vertexMap e M u L c).symm) l

/-- One carrier homotopy descends a relative primitive for an arbitrary
finite ordered cup family. Its factors are pulled back by the same actual
last-vertex map, so no extra naturality primitive is assumed. -/
theorem equivariant_uniformCup_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀q z,orderedListBoundary W (T (q+1) z)=T q (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1))
    (huclosed : ∀j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀j,TupleInvariant G (u j))
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
      evalListCochain (uniformListCup e M (fun j t => u j (fun i => L (t i)))) (T ((e+1)*M+1) z) =
        evalListCochain P (orderedListBoundary W (T ((e+1)*M+1) z))) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] F,
      (∀(g : G) z,z∈orderedComplexChains K ((e+1)*M) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
        evalListCochain (uniformListCup e M u) z=Φ (orderedListBoundary V z) := by
  refine equivariant_listCochain_primitive_of_subdivision K T hT hTaug hTeq L hL
    ((e+1)*M) (uniformListCup e M u) (uniformListCup_comp_boundary e M u huclosed) ?_ P hPinv ?_
  · intro g l
    exact tupleListCochain_map _ _ _ _ (uniformTupleCup_invariant e M u huinv g) l
  · intro z hz
    rw [evalListCochain_vertexMap]
    have he : (fun l => uniformListCup e M u (l.map L)) =
        uniformListCup e M (fun j t => u j (fun i => L (t i))) := by
      funext l
      exact uniformListCup_vertexMap e M u L l
    rw [he]
    exact hprimitive z hz

/-- Cellwise version: a primitive valid on genuine cells of the refinement
suffices, because the actual subdivision map has its proved cell support.
The output is an original invariant list primitive ready for support extension. -/
theorem equivariant_uniformCup_list_primitive_of_subdivision
    {G V W F : Type*} [Group G] [Field F] [Fintype V] [Inhabited V]
    [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V) (K' : PreAbstractSimplicialComplex W)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀q z,orderedListBoundary W (T (q+1) z)=T q (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀(g : G) q z,z∈orderedComplexChains K q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀(g : G) w,L (g • w)=g • L w)
    (e M : ℕ) (u : Fin M → TupleCochain F V (e+1))
    (huclosed : ∀j,tupleCoboundary F V (e+1) (u j)=0)
    (huinv : ∀j,TupleInvariant G (u j))
    (hTmem : ∀z,z∈orderedComplexChains K ((e+1)*M+1) →
      T ((e+1)*M+1) z ∈ orderedComplexChains K' ((e+1)*M+1))
    (P : List W → F) (hPinv : ∀(g : G) l,P (l.map (g • ·))=P l)
    (hprimitive : ∀l,l.length=(e+1)*M+1 → IsOrderedComplexWord K' l →
      evalListCochain P (orderedListBoundaryWord l) =
        uniformListCup e M (fun j t => u j (fun i => L (t i))) l) :
    ∃ φ : List V → F,
      (∀(g : G) l,l.length=(e+1)*M → IsOrderedComplexWord K l →
        φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=(e+1)*M+1 → IsOrderedComplexWord K l →
        evalListCochain φ (orderedListBoundaryWord l)=uniformListCup e M u l := by
  obtain ⟨Φ,hΦinv,hΦ⟩ := equivariant_uniformCup_primitive_of_subdivision K T hT hTaug hTeq
    L hL e M u huclosed huinv P hPinv (by
      intro z hz
      apply listChainMaps_eq_of_supported
        (evalListCochain (uniformListCup e M (fun j t => u j (fun i => L (t i)))))
        ((evalListCochain P).comp (orderedListBoundary W))
        {l | l.length=(e+1)*M+1 ∧ IsOrderedComplexWord K' l}
        (T ((e+1)*M+1) z) (hTmem z hz)
      intro l hl
      simpa only [evalListCochain_single,one_smul,LinearMap.comp_apply,
        orderedListBoundary_single] using (hprimitive l hl.1 hl.2).symm)
  let φ : List V → F := fun l => Φ (Finsupp.single l 1)
  have hφ : evalListCochain φ=Φ := by
    ext l
    simp [φ,Finsupp.lsingle_apply]
  refine ⟨φ,?_,?_⟩
  · intro g l hl hK
    have hz : Finsupp.single l (1:ℤ) ∈ orderedComplexChains K ((e+1)*M) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl,hK⟩
    have h := hΦinv g (Finsupp.single l 1) hz
    simpa only [orderedListChainMap_single,φ] using h
  · intro l hl hK
    have hz : Finsupp.single l (1:ℤ) ∈ orderedComplexChains K ((e+1)*M+1) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl,hK⟩
    have h := hΦ (Finsupp.single l 1) hz
    rw [hφ]
    simpa only [evalListCochain_single,one_smul,orderedListBoundary_single] using h.symm

end AsymptoticSierksma
