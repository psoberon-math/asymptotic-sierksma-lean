module
public import AsymptoticSierksma.CarrierComplexHomotopy
public import AsymptoticSierksma.FineStageCarryPrimitive
public import AsymptoticSierksma.ListCarryGlobal

/-! An actual finite equivariant subdivision and target carry vanishing give
an invariant primitive on the original complex by one explicit cone homotopy. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Actual chain maps commute with an equivariant vertex map. -/
theorem orderedListChainMap_intertwine {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W] (L : W → V)
    (hL : ∀ (g : G) w, L (g • w)=g • L w) (g : G) (z : OrderedListChain W) :
    orderedListChainMap (g • ·) (orderedListChainMap L z) =
      orderedListChainMap L (orderedListChainMap (g • ·) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l c =>
    simp only [orderedListChainMap_single,List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact (hL g v).symm

/-- General algebraic descent for a genuine augmented equivariant chain map.
Every hypothesis concerns explicit maps, chains, or labels; the resulting
primitive is built from the checked least-lift correction and cone homotopy. -/
theorem equivariant_carry_primitive_of_subdivision
    {V W : Type*} [Fintype V] [Inhabited V]
    (p k : ℕ) [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p)) V] [MulAction (Multiplicative (ZMod p)) W]
    (K : PreAbstractSimplicialComplex V)
    (T : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hT : ∀ n z, orderedListBoundary W (T (n+1) z)=T n (orderedListBoundary V z))
    (hTaug : T 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (hTeq : ∀ (g : Multiplicative (ZMod p)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (T n z)=T n (orderedListChainMap (g • ·) z))
    (L : W → V) (hL : ∀ (g : Multiplicative (ZMod p)) w,L (g • w)=g • L w)
    (sourceLabel : V → ZMod p) (targetLabel : W → ZMod p)
    (hsource : ∀ (g : Multiplicative (ZMod p)) v,sourceLabel (g • v)=sourceLabel v+g.toAdd)
    (htarget : ∀ (g : Multiplicative (ZMod p)) w,targetLabel (g • w)=targetLabel w+g.toAdd)
    (hzero : ∀ z, z∈orderedComplexChains K (2*(k+1)+1) →
      evalListCochain (listCarryCochain p (k+1) targetLabel) (T (2*(k+1)+1) z)=0) :
    ∃ Φ : OrderedListChain V →ₗ[ℤ] ZMod p,
      (∀ (g : Multiplicative (ZMod p)) z, z∈orderedComplexChains K (2*(k+1)) →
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
  have hAeq : ∀ (g : Multiplicative (ZMod p)) n z, z∈orderedComplexChains K n →
      orderedListChainMap (g • ·) (A n z)=A n (orderedListChainMap (g • ·) z) := by
    intro g n z hz
    change orderedListChainMap (g • ·) (orderedListChainMap L (T n z)) = _
    rw [orderedListChainMap_intertwine L hL,hTeq g n z hz]
    rfl
  have huclosed : ∀ y,u (orderedListBoundary V y)=0 := by
    intro y
    exact LinearMap.congr_fun (listCarryCochain_comp_boundary p (k+1) sourceLabel) y
  have hueq : ∀ (g : Multiplicative (ZMod p)) z,u (orderedListChainMap (g • ·) z)=u z := by
    intro g z
    dsimp only [u]
    rw [evalListCochain_vertexMap]
    congr 2
    funext l
    exact listCarryCochain_map p (k+1) sourceLabel sourceLabel _ g.toAdd (hsource g) l
  have hψeq : ∀ (g : Multiplicative (ZMod p)) z,ψ (orderedListChainMap (g • ·) z)=ψ z := by
    intro g z
    exact fineStage_carry_primitive_invariant p k Multiplicative.toAdd targetLabel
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

end AsymptoticSierksma
