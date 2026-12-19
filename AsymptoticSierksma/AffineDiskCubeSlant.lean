module
public import AsymptoticSierksma.AffineDiskPrismBoundary
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

theorem affinePrismWord_natural {V W : Type*} (f : V → W) (l : List V) :
    orderedListChainMap (Prod.map f id) (affinePrismWord l) = affinePrismWord (l.map f) := by
  induction l with
  | nil => simp [affinePrismWord]
  | cons v l ih =>
    simp only [affinePrismWord, List.map_cons, orderedListChainMap_cone, map_sub,
      orderedListChainMap_single, ih, List.map_map, Prod.map_apply, id_eq]
    rfl

theorem affinePrismOperator_natural {V W : Type*} (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (Prod.map f id) (affinePrismOperator V c) =
      affinePrismOperator W (orderedListChainMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [affinePrismWord_natural]

/-- Vertex set of an iterated product of oriented intervals over V. -/
abbrev affineCubeSlots (V : Type*) : ℕ → Type _
  | 0 => V
  | q+1 => affineCubeSlots V q × Fin 2

/-- The actual 2(q+1) coordinate face insertions. -/
inductive AffineCubeSide (V : Type*) : (q : ℕ) →
    (affineCubeSlots V q → affineCubeSlots V (q+1)) → Prop
  | endpoint (q : ℕ) (a : Fin 2) : AffineCubeSide V q (affineIntervalEnd a)
  | lift {q : ℕ} (f : affineCubeSlots V q → affineCubeSlots V (q+1)) :
      AffineCubeSide V q f → AffineCubeSide V (q+1) (Prod.map f id)

def affineCubePrism {V : Type*} : (q : ℕ) →
    OrderedListChain V →ₗ[ℤ] OrderedListChain (affineCubeSlots V q)
  | 0 => LinearMap.id
  | q+1 => (affinePrismOperator _).comp (affineCubePrism q)

/-- A relative cochain vanishes on each coordinate face separately. -/
def AffineCubeRelative {V M : Type*} [AddCommGroup M] : (q : ℕ) →
    (OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] M) → Prop
  | 0,_ => True
  | q+1,P => ∀ f, AffineCubeSide V q f → ∀ c, P (orderedListChainMap f c) = 0

theorem affineCubeRelative_integrate {V M : Type*} [AddCommGroup M] (q : ℕ)
    (P : OrderedListChain (affineCubeSlots V (q+1)) →ₗ[ℤ] M)
    (hP : AffineCubeRelative (V:=V) (q+1) P) :
    AffineCubeRelative (V:=V) q (P.comp (affinePrismOperator _)) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro f hf c
    change P (affinePrismOperator _ (orderedListChainMap f c)) = 0
    rw [←affinePrismOperator_natural]
    exact hP _ (.lift f hf) _

/-- Exact relative Stokes formula on the full iterated prism.
The boundary condition is solely vanishing on the actual cubical faces. -/
theorem affineCube_relative_slant {V M : Type*} [AddCommGroup M] (q : ℕ)
    (P : OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] M) (hP : AffineCubeRelative (V:=V) q P)
    (c : OrderedListChain V) :
    P (orderedListBoundary _ (affineCubePrism q c)) =
      (-1:ℤ)^q • P (affineCubePrism q (orderedListBoundary V c)) := by
  induction q with
  | zero => simp [affineCubePrism]
  | succ q ih =>
    change P (orderedListBoundary _ (affinePrismOperator _ (affineCubePrism q c))) = _
    rw [affineInterval_relative_slant P _ (hP _ (.endpoint q 0) _) (hP _ (.endpoint q 1) _)]
    have h := ih (P.comp (affinePrismOperator _)) (affineCubeRelative_integrate q P hP)
    simp only [LinearMap.comp_apply] at h
    rw [h]
    simp [affineCubePrism,pow_succ]
end AsymptoticSierksma
