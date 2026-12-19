module
public import AsymptoticSierksma.EquivariantCarryDescent
public import AsymptoticSierksma.FineStageCarryPrimitive
public import AsymptoticSierksma.SignListCochains
public import AsymptoticSierksma.ListCarryGlobal

/-! An actual finite equivariant subdivision and target sign vanishing give
an invariant primitive on the original complex by one explicit cone homotopy. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The actual sign cup cochain pulls back along any vertex map. -/
theorem evalListSign_vertexMap {V W : Type*} (n : ℕ)
    (label : W → ZMod 2) (a : V → W) (z : OrderedListChain V) :
    evalListCochain (listSignCochain n label) (orderedListChainMap a z) =
      evalListCochain (listSignCochain n (fun v => label (a v))) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listSignCochain_map n (fun v => label (a v)) label a 0
    (fun v => (add_zero _).symm) l

/-- The explicit sign-power transgression is translation invariant. -/
theorem signPrimitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (n : ℕ) (χ : G → ZMod 2) (a b : V → ZMod 2)
    (ha : ∀ g v, a (g • v)=a v+χ g) (hb : ∀ g v, b (g • v)=b v+χ g)
    (g : G) (z : OrderedListChain V) :
    evalListCochain (listSignPrimitive n a b) (orderedListChainMap (g • ·) z) =
      evalListCochain (listSignPrimitive n a b) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listSignPrimitive_map n a b a b (g • ·) (χ g) (ha g) (hb g) l

/-- General algebraic descent for a genuine augmented equivariant chain map.
Every hypothesis concerns explicit maps, chains, or labels; the resulting
primitive is built from the checked sign-label correction and cone homotopy. -/
theorem equivariant_sign_primitive_of_subdivision
    {V W : Type*} [Fintype V] [Inhabited V]
    (k : ℕ)
    [MulAction (Multiplicative (ZMod 2)) V] [MulAction (Multiplicative (ZMod 2)) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : Multiplicative (ZMod 2)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : Multiplicative (ZMod 2)) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod 2) (targetLabel : W → ZMod 2)
    (hsource : ∀ (g : Multiplicative (ZMod 2)) v,sourceLabel (g • v)=sourceLabel v+g.toAdd)
    (htarget : ∀ (g : Multiplicative (ZMod 2)) w,targetLabel (g • w)=targetLabel w+g.toAdd)
    (hzero : ∀ z, z∈orderedComplexChains K (k+2) →
      evalListCochain (listSignCochain (k+1) targetLabel) (T (k+2) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod 2,
      (∀ (g : Multiplicative (ZMod 2)) z, z∈orderedComplexChains K (k+1) →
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
  have hAeq : ∀ (g : Multiplicative (ZMod 2)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listSignCochain_comp_boundary (k+1) sourceLabel) y
  have hueq : ∀ (g : Multiplicative (ZMod 2)) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listSignCochain_map (k+1) sourceLabel sourceLabel _ g.toAdd (hsource g) l
  have hψeq : ∀ (g : Multiplicative (ZMod 2)) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact signPrimitive_invariant k Multiplicative.toAdd targetLabel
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
