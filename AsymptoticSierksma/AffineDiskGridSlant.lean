module
public import AsymptoticSierksma.AffineDiskGrid
public import AsymptoticSierksma.AffineDiskSlantPrimitive
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def gridEdgeSign {L : ℕ} (i : Fin L) : ℤ := if i.val%2=0 then 1 else -1

def gridEdgeMap {L : ℕ} (i : Fin L) (b : Fin 2) : Fin (L+1) :=
  if b=0 then gridEvenEndpoint i else gridOddEndpoint i

theorem gridEdge_telescope {M : Type*} [AddCommGroup M] {L : ℕ} (u : Fin (L+1) → M) :
    ∑ i : Fin L, gridEdgeSign i • (u (gridOddEndpoint i) - u (gridEvenEndpoint i)) =
      u (Fin.last L) - u 0 := by
  have h (i : Fin L) : gridEdgeSign i • (u (gridOddEndpoint i) - u (gridEvenEndpoint i)) =
      u i.succ - u i.castSucc := by
    by_cases hi : i.val%2=0 <;> simp [gridEdgeSign,gridOddEndpoint,gridEvenEndpoint,hi,Fin.succ,Fin.castSucc] <;> rfl
  simp_rw [h]
  clear h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have h' := ih (fun i => u i.castSucc)
    simp only [Fin.succ_castSucc] at *
    rw [h']
    change u _ - u (0:Fin (L+2)) + (u (Fin.last (L+1)) - u _) = _
    abel

theorem affineListMap_twice {V W T : Type*} (f : V → W) (g : W → T) (c : OrderedListChain V) :
    orderedListChainMap g (orderedListChainMap f c) = orderedListChainMap (g ∘ f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a => simp [List.map_map]

def gridEnd {V : Type*} {L : ℕ} (i : Fin (L+1)) (v : V) := (v,i)

def affineGridIntervalPrism (L : ℕ) (V : Type*) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (V × Fin (L+1)) :=
  ∑ i : Fin L, gridEdgeSign i • (orderedListChainMap (Prod.map id (gridEdgeMap i))).comp (affinePrismOperator V)

@[simp] theorem affineGridIntervalPrism_apply {L : ℕ} {V : Type*} (c : OrderedListChain V) :
    affineGridIntervalPrism L V c = ∑ i : Fin L, gridEdgeSign i •
      orderedListChainMap (Prod.map id (gridEdgeMap i)) (affinePrismOperator V c) := by
  simp [affineGridIntervalPrism,LinearMap.sum_apply]

theorem affineGridIntervalPrism_boundary {V : Type*} (L : ℕ) (c : OrderedListChain V) :
    orderedListBoundary _ (affineGridIntervalPrism L V c) +
      affineGridIntervalPrism L V (orderedListBoundary _ c) =
    orderedListChainMap (gridEnd (Fin.last L)) c - orderedListChainMap (gridEnd (0:Fin (L+1))) c := by
  simp only [affineGridIntervalPrism_apply,map_sum,map_smul,←Finset.sum_add_distrib,←smul_add,
    ←orderedListChainMap_boundary,←map_add,affineInterval_prism_boundary,map_sub,affineListMap_twice]
  have he (i : Fin L) (b : Fin 2) : (Prod.map id (gridEdgeMap i)) ∘ (affineIntervalEnd b : V → _) =
      gridEnd (gridEdgeMap i b) := rfl
  simp only [he,gridEdgeMap,one_ne_zero,ite_false,ite_true]
  exact gridEdge_telescope (fun i : Fin (L+1) => orderedListChainMap (gridEnd i) c)

theorem affineGridIntervalPrism_natural {V W : Type*} (L : ℕ) (f : V → W) (c : OrderedListChain V) :
    orderedListChainMap (Prod.map f id) (affineGridIntervalPrism L V c) =
      affineGridIntervalPrism L W (orderedListChainMap f c) := by
  simp only [affineGridIntervalPrism_apply,map_sum,map_smul,←affinePrismOperator_natural,
    affineListMap_twice]
  rfl
end AsymptoticSierksma
