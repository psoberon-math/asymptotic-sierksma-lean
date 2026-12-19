module
public import AsymptoticSierksma.AffineDiskGridSuspension
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

abbrev affineGridCubeSlots (L : ℕ) (V : Type*) : ℕ → Type _
  | 0 => V
  | q+1 => affineGridCubeSlots L V q × Fin (L+1)

def affineGridCubeMap (L : ℕ) {V W : Type*} (f : V → W) :
    (q : ℕ) → affineGridCubeSlots L V q → affineGridCubeSlots L W q
  | 0 => f
  | q+1 => Prod.map (affineGridCubeMap L f q) id

def affineGridCubePrism (L : ℕ) {V : Type*} : (q : ℕ) →
    OrderedListChain V →ₗ[ℤ] OrderedListChain (affineGridCubeSlots L V q)
  | 0 => LinearMap.id
  | q+1 => (affineGridIntervalPrism L _).comp (affineGridCubePrism L q)

theorem affineGridCubePrism_natural {V W : Type*} (L q : ℕ) (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (affineGridCubeMap L f q) (affineGridCubePrism L q c) =
      affineGridCubePrism L q (orderedListChainMap f c) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [affineGridCubePrism,LinearMap.comp_apply,affineGridCubeMap,affineGridIntervalPrism_natural,ih]

inductive AffineGridCubeSide (L : ℕ) (V : Type*) : (q : ℕ) →
    (affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)) → Prop
  | lo (q : ℕ) : AffineGridCubeSide L V q (gridEnd 0)
  | hi (q : ℕ) : AffineGridCubeSide L V q (gridEnd (Fin.last L))
  | lift {q : ℕ} (f : affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)) :
      AffineGridCubeSide L V q f → AffineGridCubeSide L V (q+1) (Prod.map f id)

def AffineGridCubeRelative (L : ℕ) {V M : Type*} [AddCommGroup M] : (q : ℕ) →
    (OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M) → Prop
  | 0,_ => True
  | q+1,P => ∀ f, AffineGridCubeSide L V q f → ∀ c, P (orderedListChainMap f c) = 0

theorem affineGridCube_relative_slant {V M : Type*} [AddCommGroup M] (L q : ℕ)
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M) (hP : AffineGridCubeRelative L q P)
    (c : OrderedListChain V) :
    P (orderedListBoundary _ (affineGridCubePrism L q c)) =
      (-1:ℤ)^q • P (affineGridCubePrism L q (orderedListBoundary V c)) := by
  induction q with
  | zero => simp [affineGridCubePrism]
  | succ q ih =>
    let c' := affineGridCubePrism L q c
    have h := congrArg P (affineGridIntervalPrism_boundary L c')
    simp only [map_add,map_sub,hP _ (.lo q) c',hP _ (.hi q) c',sub_self,add_eq_zero_iff_eq_neg] at h
    have hside : AffineGridCubeRelative (V:=V) L q (P.comp (affineGridIntervalPrism L _)) := by
      cases q with
      | zero => trivial
      | succ q =>
        intro f hf d
        change P (affineGridIntervalPrism L _ (orderedListChainMap f d)) = 0
        rw [←affineGridIntervalPrism_natural]
        exact hP _ (.lift f hf) _
    change P (orderedListBoundary _ (affineGridIntervalPrism L _ c')) = _
    rw [h]
    have hs := ih (P.comp (affineGridIntervalPrism L _)) hside
    simp only [LinearMap.comp_apply] at hs
    dsimp [c']
    rw [hs]
    simp [affineGridCubePrism,pow_succ]

def affineGridCubeSuspension {V F : Type*} [Field F] {L m : ℕ} (b : Fin (L+1) → F)
    (u : TupleCochain F V m) : (q : ℕ) → TupleCochain F (affineGridCubeSlots L V q) (m+q)
  | 0 => u
  | q+1 => affineGridSuspension b (affineGridCubeSuspension b u q)

theorem affineGridCubePrism_homogeneous {V : Type*} {m : ℕ} (L q : ℕ) {c : OrderedListChain V}
    (hc : c ∈ homogeneousListChains V m) :
    affineGridCubePrism L q c ∈ homogeneousListChains (affineGridCubeSlots L V q) (m+q) := by
  induction q with
  | zero => exact hc
  | succ q ih => exact affineGridIntervalPrism_homogeneous ih

theorem affineGridCube_integrate_suspension {V F : Type*} [Field F] (L m q : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1) (u : TupleCochain F V m)
    (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) (affineGridCubePrism L q c) =
      affineCubeOrientationSign m q • evalListCochain (tupleListCochain (m+1) u) c := by
  induction q with
  | zero => simp [affineGridCubePrism,affineGridCubeSuspension,affineCubeOrientationSign]
  | succ q ih =>
    change evalListCochain (tupleListCochain _ (affineGridSuspension b (affineGridCubeSuspension b u q)))
      (affineGridIntervalPrism L _ (affineGridCubePrism L q c)) = _
    rw [affineGridInterval_integrate_suspension _ _ hb _ _ (affineGridCubePrism_homogeneous L q hc),ih,
      affineCubeOrientationSign,mul_smul]

/-- Slant the relative primitive along the actual signed chain of a grid of arbitrary fineness. -/
theorem affineGridCube_descend_relative_primitive {V F : Type*} [Field F] (L m q : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1) (u : TupleCochain F V m)
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] F)
    (hside : AffineGridCubeRelative L q P) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m)
    (hexact : evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q))
      (affineGridCubePrism L q c) = P (orderedListBoundary _ (affineGridCubePrism L q c))) :
    evalListCochain (tupleListCochain (m+1) u) c =
      (affineCubeOrientationSign m q * (-1:ℤ)^q) • P (affineGridCubePrism L q (orderedListBoundary V c)) := by
  rw [affineGridCube_integrate_suspension _ _ _ _ hb _ _ hc,affineGridCube_relative_slant _ _ _ hside] at hexact
  rw [mul_smul,←hexact,←mul_smul,←sq,affineCubeOrientationSign_sq,one_smul]
end AsymptoticSierksma
