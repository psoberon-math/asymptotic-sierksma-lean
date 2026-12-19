module
public import AsymptoticSierksma.IteratedRelativeCarrier
public import AsymptoticSierksma.UniformCupCarrierDescent
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The explicit primitive after actual iterated subdivision and carrier
homotopy is invariant, solves the original equation on genuine cells, and
stays zero separately on every prescribed original side. -/
theorem exists_iterated_relative_list_primitive {F Q : Type*} [Field F]
    (K : EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback : BarycentricVertex K.geometry.complex)
    (L : (r:ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hLm : ∀r s,L r s∈s.val)
    (hLe : ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s)
    (r n:ℕ) (u:List K.geometry.Vertex→F)
    (huclosed : (evalListCochain u).comp (orderedListBoundary K.geometry.Vertex)=0)
    (huinv : ∀(g:G) l,u (l.map (g • ·))=u l)
    (P:List (K.iterate r).geometry.Vertex→F)
    (hPinv : ∀(g:G) l,P (l.map (g • ·))=P l)
    (hP : ∀l,l.length=n+1 →IsOrderedComplexWord (K.iterate r).geometry.complex l →
      evalListCochain P (orderedListBoundaryWord l)=u (l.map (iteratedCarrierSelector K L r)))
    (B:Q→Set K.geometry.Vertex)
    (huB : ∀j l,(∀v∈l,v∈B j) →u l=0)
    (hPB : ∀j l,(∀v∈l,v∈iteratedSideCarrier K (B j) r) →P l=0) :
    ∃Φ:OrderedListChain K.geometry.Vertex→ₗ[ℤ]F,
      (∀(g:G) z,z∈orderedComplexChains K.geometry.complex n →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      (∀z,z∈orderedComplexChains K.geometry.complex (n+1) →
        evalListCochain u z=Φ (orderedListBoundary K.geometry.Vertex z)) ∧
      ∀j z,z∈orderedComplexChains K.geometry.complex n →
        z∈orderedListSupported K.geometry.Vertex n (B j) →Φ z=0 := by
  let T:=fun q=>iteratedCellBarycentricChainMap K fallback q r
  let l:=iteratedCarrierSelector K L r
  let A:=fun q=>(orderedListChainMap l).comp (T q)
  have hl : ∀(g:G) w,l (g • w)=g • l w := iteratedCarrierSelector_equivariant K L hLe r
  have hT : ∀q z,orderedListBoundary (K.iterate r).geometry.Vertex (T (q+1) z)=
      T q (orderedListBoundary K.geometry.Vertex z) := fun q z=>
    iteratedCellBarycentricChainMap_boundary K fallback q r z
  have hTeq : ∀(g:G) q z,z∈orderedComplexChains K.geometry.complex q →
      orderedListChainMap (g • ·) (T q z)=T q (orderedListChainMap (g • ·) z) :=
    fun g q z hz=>iteratedCellBarycentricChainMap_equivariant K fallback q r z hz g
  have hA : ∀q z,orderedListBoundary K.geometry.Vertex (A (q+1) z)=
      A q (orderedListBoundary K.geometry.Vertex z) := by
    intro q z
    change orderedListBoundary K.geometry.Vertex (orderedListChainMap l (T (q+1) z))=_
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,T,iteratedCellBarycentricChainMap_empty]
  have hAeq : ∀(g:G) q z,z∈orderedComplexChains K.geometry.complex q →
      orderedListChainMap (g • ·) (A q z)=A q (orderedListChainMap (g • ·) z) := by
    intro g q z hz
    change orderedListChainMap (g • ·) (orderedListChainMap l (T q z))=_
    rw [orderedListChainMap_intertwine l hl,hTeq g q z hz]
    rfl
  have hueq : ∀(g:G) z,evalListCochain u (orderedListChainMap (g • ·) z)=evalListCochain u z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext w
    exact huinv g w
  have hPeq : ∀(g:G) z,evalListCochain P (orderedListChainMap (g • ·) z)=evalListCochain P z := by
    intro g z
    rw [evalListCochain_vertexMap]
    congr 2
    funext w
    exact hPinv g w
  refine ⟨carrierDescendedPrimitive A firstListAnchor T (evalListCochain u) (evalListCochain P) n,?_,?_,?_⟩
  · intro g z hz
    exact carrierDescendedPrimitive_invariant_on_complex K.geometry.complex A T
      (evalListCochain u) (evalListCochain P) (g • ·) (g • ·)
      (hAeq g) (hTeq g) (hueq g) (hPeq g) n z hz
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K.geometry.complex A firstListAnchor
      hA hAaug T hT n (evalListCochain u) (evalListCochain P)
      (fun y=>LinearMap.congr_fun huclosed y) z hz
    change evalListCochain u (orderedListChainMap l (T (n+1) z))=_
    rw [evalListCochain_vertexMap]
    apply listChainMaps_eq_of_supported (evalListCochain (fun w=>u (w.map l)))
      ((evalListCochain P).comp (orderedListBoundary (K.iterate r).geometry.Vertex))
      {w | w.length=n+1 ∧ IsOrderedComplexWord (K.iterate r).geometry.complex w}
      (T (n+1) z) (iteratedCellBarycentricChainMap_supported K fallback (n+1) r z hz)
    intro w hw
    simpa only [evalListCochain_single,one_smul,LinearMap.comp_apply,orderedListBoundary_single]
      using (hP w hw.1 hw.2).symm
  · intro j z hzK hzB
    apply iteratedCellDescendedPrimitive_zero_on_side K fallback L hLm (B j) r n
      (evalListCochain u) (evalListCochain P) _ _ z hzK hzB
    · intro y hy
      apply listChainMap_zero_of_supported _ {w | w.length=n+1 ∧ ∀v∈w,v∈B j} y hy
      intro w hw
      simp only [evalListCochain_single,one_smul]
      exact huB j w hw.2
    · intro y hy
      apply listChainMap_zero_of_supported _
        {w | w.length=n ∧ ∀v∈w,v∈iteratedSideCarrier K (B j) r} y hy
      intro w hw
      simp only [evalListCochain_single,one_smul]
      exact hPB j w hw.2

end AsymptoticSierksma
