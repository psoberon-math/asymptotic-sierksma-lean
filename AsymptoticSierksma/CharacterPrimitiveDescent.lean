module
public import AsymptoticSierksma.EquivariantSignDescent
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Local carry descent for an arbitrary source group. Both actual label
functions transform through the same character; its kernel may be nontrivial.
The primitive is constructed from least-lift correction and the actual chain homotopy. -/
theorem character_carry_primitive_of_subdivision
    {G V W : Type*} [Group G] [Fintype V] [Inhabited V]
    (p k : ℕ) [Fact p.Prime] (χ : G→ZMod p)
    [MulAction (G) V] [MulAction (G) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : G) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod p) (targetLabel : W → ZMod p)
    (hsource : ∀ (g : G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (htarget : ∀ (g : G) w,targetLabel (g • w)=targetLabel w+χ g)
    (hzero : ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod p,
      (∀ (g : G) z, z∈orderedComplexChains K (2*(k+1)) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
        evalListCochain (listCarryCochain p (k+1) sourceLabel) z =
          Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun n => (orderedListChainMap L).comp (T n)
  let u := evalListCochain (listCarryCochain p (k+1) sourceLabel)
  let ψ := evalListCochain (listCarryPrimitive p k targetLabel (fun w => sourceLabel (L w)))
  have hA : ∀ n z, orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z) := by
    intro n z
    change orderedListBoundary V (orderedListChainMap L (T (n+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,hTaug]
  have hAeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listCarryCochain_comp_boundary p (k+1) sourceLabel) y
  have hueq : ∀ (g : G) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listCarryCochain_map p (k+1) sourceLabel sourceLabel _ (χ g) (hsource g) l
  have hψeq : ∀ (g : G) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact fineStage_carry_primitive_invariant p k χ targetLabel
      (fun w => sourceLabel (L w)) htarget
      (fun g w => by rw [hL,hsource]) g z
  refine ⟨carrierDescendedPrimitive A firstListAnchor T u ψ (2*(k+1)),?_,?_⟩
  · intro g z hz
    have hh := firstVertexHomotopy_natural_on_complex K A A (g • ·)
      (hAeq g) (2*(k+1)) z hz
    simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [←hTeq g _ z hz,hψeq,←hh,hueq]
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug
      T hT (2*(k+1)) u ψ huclosed z hz
    have hnat := LinearMap.congr_fun (listCarryPrimitive_comp_boundary p k targetLabel
      (fun w => sourceLabel (L w))) (T (2*(k+1)+1) z)
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hzero z hz,sub_zero] at hnat
    change u (orderedListChainMap L (T (2*(k+1)+1) z)) = _
    rw [show u = evalListCochain (listCarryCochain p (k+1) sourceLabel) from rfl,
      evalListCarry_vertexMap]
    exact hnat.symm


/-- The degree-one sign analogue for an arbitrary source group acting
through a binary character. No free action on the entire character target
representation is required. -/
theorem character_sign_primitive_of_subdivision
    {G V W : Type*} [Group G] [Fintype V] [Inhabited V]
    (k : ℕ) (χ : G→ZMod 2)
    [MulAction (G) V] [MulAction (G) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : G) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod 2) (targetLabel : W → ZMod 2)
    (hsource : ∀ (g : G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (htarget : ∀ (g : G) w,targetLabel (g • w)=targetLabel w+χ g)
    (hzero : ∀ z, z∈orderedComplexChains K (k+2) →
      evalListCochain (listSignCochain (k+1) targetLabel) (T (k+2) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod 2,
      (∀ (g : G) z, z∈orderedComplexChains K (k+1) →
        Φ (orderedListChainMap (g • ·) z)=Φ z) ∧
      ∀ z, z∈orderedComplexChains K (k+2) →
        evalListCochain (listSignCochain (k+1) sourceLabel) z =
          Φ (orderedListBoundary V z) := by
  let A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
    fun n => (orderedListChainMap L).comp (T n)
  let u := evalListCochain (listSignCochain (k+1) sourceLabel)
  let ψ := evalListCochain (listSignPrimitive k targetLabel (fun w => sourceLabel (L w)))
  have hA : ∀ n z, orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z) := by
    intro n z
    change orderedListBoundary V (orderedListChainMap L (T (n+1) z)) = _
    rw [←orderedListChainMap_boundary,hT]
    rfl
  have hAaug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1 := by
    simp [A,hTaug]
  have hAeq : ∀ (g : G) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listSignCochain_comp_boundary (k+1) sourceLabel) y
  have hueq : ∀ (g : G) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listSignCochain_map (k+1) sourceLabel sourceLabel _ (χ g) (hsource g) l
  have hψeq : ∀ (g : G) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact signPrimitive_invariant k χ targetLabel
      (fun w => sourceLabel (L w)) htarget
      (fun g w => by rw [hL,hsource]) g z
  refine ⟨carrierDescendedPrimitive A firstListAnchor T u ψ (k+1),?_,?_⟩
  · intro g z hz
    have hh := firstVertexHomotopy_natural_on_complex K A A (g • ·)
      (hAeq g) (k+1) z hz
    simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
    rw [←hTeq g _ z hz,hψeq,←hh,hueq]
  · intro z hz
    apply carrierHomotopy_primitive_descent_on_complex K A firstListAnchor hA hAaug
      T hT (k+1) u ψ huclosed z hz
    have hnat := LinearMap.congr_fun (listSignPrimitive_comp_boundary k targetLabel
      (fun w => sourceLabel (L w))) (T (k+2) z)
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,hzero z hz,sub_zero] at hnat
    change u (orderedListChainMap L (T (k+2) z)) = _
    rw [show u = evalListCochain (listSignCochain (k+1) sourceLabel) from rfl,
      evalListSign_vertexMap]
    exact hnat.symm

end AsymptoticSierksma
