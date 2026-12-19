module
public import AsymptoticSierksma.AffineDiskGridSlant
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Cup with the coboundary of a function on the actual interval vertices. -/
def affineGridSuspension {V F : Type*} [Field F] {L m : ℕ}
    (b : Fin (L+1) → F) (u : TupleCochain F V m) : TupleCochain F (V × Fin (L+1)) (m+1) :=
  fun v => u (fun i => (v i.castSucc).1) *
    (b (v (Fin.last (m+1))).2 - b (v (Fin.last m).castSucc).2)

theorem affineGridSuspension_simplex {F V : Type*} [Field F] {L m : ℕ} (b : Fin (L+1) → F)
    (u : TupleCochain F V m) (x : Fin (m+1) → V) (i : Fin L) (j : Fin (m+1)) :
    affineGridSuspension b u (Prod.map id (gridEdgeMap i) ∘ affineIntervalPrismVertex x j) =
      if j=Fin.last m then u x * (b (gridOddEndpoint i) - b (gridEvenEndpoint i)) else 0 := by
  classical
  by_cases h : j=Fin.last m
  · subst j
    have he : (fun t : Fin (m+1) => (affineIntervalPrismVertex x (Fin.last m) t.castSucc).1)=x := by
      funext t
      simp [affineIntervalPrismVertex,show t.val≤m by omega]
    unfold affineGridSuspension
    change u (fun t => (affineIntervalPrismVertex x (Fin.last m) t.castSucc).1) * _ = _
    rw [he]
    simp [affineIntervalPrismVertex,gridEdgeMap]
  · have hj : j.val<m := by
      have hn : j.val≠m := fun he => h (Fin.ext he)
      omega
    simp [affineGridSuspension,affineIntervalPrismVertex,h,show ¬m≤j.val by omega,
      show ¬m+1≤j.val by omega]

theorem affineGridInterval_integrate_suspension {V F : Type*} [Field F] {L : ℕ} (m : ℕ)
    (b : Fin (L+1) → F) (hb : b (Fin.last L) - b 0 = 1)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+2) (affineGridSuspension b u)) (affineGridIntervalPrism L V c) =
      (-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u) c := by
  classical
  apply listChainMaps_eq_of_supported
    ((evalListCochain (tupleListCochain (m+2) (affineGridSuspension b u))).comp (affineGridIntervalPrism L V))
    ((-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u)) _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,affineGridIntervalPrism_apply,
    affinePrismOperator_single,one_smul,affinePrismWord_eq_staircase,map_sum,map_smul,
    orderedListChainMap_single,List.map_ofFn,evalListCochain_single,tupleListCochain_ofFn,
    affineGridSuspension_simplex]
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Fin.val_last]
  simp_rw [zsmul_eq_mul]
  have re (i : Fin L) : (gridEdgeSign i : F) * (((-1:ℤ)^m : ℤ) * (u w * (b (gridOddEndpoint i) - b (gridEvenEndpoint i))) : F) =
      (((-1:ℤ)^m : ℤ) * u w : F) * ((gridEdgeSign i : F) * (b (gridOddEndpoint i) - b (gridEvenEndpoint i))) := by ring
  simp_rw [re]
  rw [←Finset.mul_sum]
  have ht := gridEdge_telescope b
  simp_rw [zsmul_eq_mul] at ht
  rw [ht,hb,mul_one]

theorem affineGridIntervalPrism_homogeneous {V : Type*} {m L : ℕ} {c : OrderedListChain V}
    (hc : c∈homogeneousListChains V m) :
    affineGridIntervalPrism L V c ∈ homogeneousListChains (V × Fin (L+1)) (m+1) := by
  rw [affineGridIntervalPrism_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply orderedListMap_mem_of_supported _ _ _ _ (affinePrismOperator_homogeneous hc)
  intro l hl
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  simpa using hl
end AsymptoticSierksma
