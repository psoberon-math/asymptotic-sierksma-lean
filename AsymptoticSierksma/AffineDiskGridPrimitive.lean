module
public import AsymptoticSierksma.AffineDiskGridCube
public import AsymptoticSierksma.AffineDiskAssembly

/-! The literal moving carry reference is recovered from a relative suspended
primitive on a grid of any fineness, with its integral signs and cyclic action. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The actual winding cup coefficient on original position/color tuples. -/
def affineDiskCarryTuple (p k:ℕ) :
    TupleCochain (ZMod p) (Fin (2*k+1)×ZMod p) (2*k) :=
  fun w=>carryCupCoefficient p k (fun i=>(w i).2)

@[simp] theorem affineDiskCarryTuple_vertexWord (p k:ℕ) [Fact p.Prime]
    (σ:OrderedJoinFace (2*k) (2*k) (ZMod p)) :
    tupleListCochain (2*k+1) (affineDiskCarryTuple p k) σ.vertexWord=carryCupCochain p k σ := by
  rw [OrderedJoinFace.vertexWord,tupleListCochain_ofFn]
  rfl

/-- The actual slanted list primitive, with both orientation signs included. -/
def affineGridSlantListPrimitive {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (l:List V) : F :=
  (affineCubeOrientationSign m q*(-1:ℤ)^q) • P (affineGridCubePrism L q (Finsupp.single l 1))

theorem eval_affineGridSlantListPrimitive {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (c:OrderedListChain V) :
    evalListCochain (affineGridSlantListPrimitive L m q P) c=
      (affineCubeOrientationSign m q*(-1:ℤ)^q) • P (affineGridCubePrism L q c) := by
  have he : evalListCochain (affineGridSlantListPrimitive L m q P)=
      ((affineCubeOrientationSign m q*(-1:ℤ)^q) • P).comp (affineGridCubePrism L q) := by
    ext l
    simp only [Finsupp.lsingle_apply,evalListCochain_single,one_smul,affineGridSlantListPrimitive,
      LinearMap.comp_apply,LinearMap.smul_apply]
  exact congrArg (fun T:OrderedListChain V→ₗ[ℤ]F=>T c) he

/-- Cyclic invariance survives the actual signed grid integration. -/
theorem affineGridSlantListPrimitive_invariant {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (f:V→V)
    (hinv:∀c,P (orderedListChainMap (affineGridCubeMap L f q) c)=P c) (l:List V) :
    affineGridSlantListPrimitive L m q P (l.map f)=affineGridSlantListPrimitive L m q P l := by
  have hn := affineGridCubePrism_natural L q f (Finsupp.single l 1)
  rw [orderedListChainMap_single] at hn
  unfold affineGridSlantListPrimitive
  rw [←hn,hinv]

/-- A relative primitive for the actual suspended carry cochain on every bad
product cell yields the exact original bad-face primitive needed for counting. -/
theorem affineDisk_bad_primitive_at_of_grid_relative {n r p d k:ℕ} [Fact p.Prime]
    {D:Type*} (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (L q:ℕ) (b:Fin (L+1)→ZMod p) (hb:b (Fin.last L)-b 0=1)
    (P:OrderedListChain (affineGridCubeSlots L (Fin (2*k+1)×ZMod p) q)→ₗ[ℤ]ZMod p)
    (hside:AffineGridCubeRelative L q P)
    (hinv:∀(g:ZMod p) c,P (orderedListChainMap
      (affineGridCubeMap L (fun v:Fin (2*k+1)×ZMod p=>(v.1,v.2+g)) q) c)=P c)
    (hexact:∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
      affineDiskBadFace (r:=r) d f t (2*k) σ→
      evalListCochain (tupleListCochain (2*k+q+1)
        (affineGridCubeSuspension b (affineDiskCarryTuple p k) q))
        (affineGridCubePrism L q (Finsupp.single σ.vertexWord 1))=
      P (orderedListBoundary _ (affineGridCubePrism L q (Finsupp.single σ.vertexWord 1)))) :
    ∃φ:List (Fin (2*k+1)×ZMod p)→ZMod p,
      (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),affineDiskBadFace (r:=r) d f t (2*k) σ→
        carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  refine ⟨affineGridSlantListPrimitive L (2*k) q P,?_,?_⟩
  · intro σ g
    rw [OrderedJoinFace.vertexWord_translate]
    exact affineGridSlantListPrimitive_invariant L (2*k) q P _ (hinv g) σ.vertexWord
  · intro σ hσ
    have hc : Finsupp.single σ.vertexWord (1:ℤ)∈
        homogeneousListChains (Fin (2*k+1)×ZMod p) (2*k) :=
      Finsupp.single_mem_supported ℤ _ σ.vertexWord_length
    have h := affineGridCube_descend_relative_primitive L (2*k) q b hb
      (affineDiskCarryTuple p k) P hside (Finsupp.single σ.vertexWord 1) hc (hexact σ hσ)
    simp only [evalListCochain_single,one_smul,affineDiskCarryTuple_vertexWord,
      orderedListBoundary_single] at h
    rw [eval_affineGridSlantListPrimitive]
    simpa only [one_smul] using h

end AsymptoticSierksma
