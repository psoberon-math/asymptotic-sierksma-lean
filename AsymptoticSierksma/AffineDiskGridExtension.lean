module
public import AsymptoticSierksma.AffineDiskGridBadComplex
public import AsymptoticSierksma.AffineDiskGridAction
public import AsymptoticSierksma.AffineDiskGridPrimitive
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Extend a genuine cell cochain by zero on other degrees and invalid words. -/
def affineExtendCell {V M : Type*} [Fintype V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M) :
    OrderedListChain V →ₗ[ℤ] M := by
  classical
  exact evalListCochain (fun l => if l.length=n ∧ IsOrderedComplexWord K l then P (Finsupp.single l 1) else 0)

theorem affineExtendCell_eq {V M : Type*} [Fintype V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M)
    (c : OrderedListChain V) (hc : c∈orderedComplexChains K n) : affineExtendCell K n P c=P c := by
  classical
  apply listChainMaps_eq_of_supported _ _ _ c hc
  intro l hl
  change l.length=n ∧ IsOrderedComplexWord K l at hl
  simp [affineExtendCell,hl]

theorem affineOrderedWord_smul {G V : Type*} [Group G] [MulAction G V] [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (hK : ∀(g:G) s,s∈K→g • s∈K)
    (l : List V) (g : G) : IsOrderedComplexWord K (l.map (g • ·)) ↔ IsOrderedComplexWord K l := by
  classical
  have forward (a : G) (w : List V) (hw : IsOrderedComplexWord K w) : IsOrderedComplexWord K (w.map (a • ·)) := by
    obtain ⟨hn,hem|hf⟩ := hw
    · subst w
      exact ⟨by simp,Or.inl rfl⟩
    · refine ⟨hn.map (MulAction.injective a),Or.inr ?_⟩
      let T := @List.toFinset V (fun _ _ => Classical.propDecidable _) w
      have ht : T∈K := hf
      have hs := hK a T ht
      convert! hs using 1
      ext v
      simp [Finset.smul_finset_def,T,List.mem_map]
  refine ⟨fun h => ?_,forward g l⟩
  have hi := forward g⁻¹ _ h
  simpa [List.map_map,Function.comp_def] using hi

theorem affineExtendCell_invariant {G V M : Type*} [Group G] [MulAction G V] [Fintype V] [DecidableEq V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (hK : ∀(g:G) s,s∈K→g • s∈K)
    (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M)
    (hi : ∀(g:G) c,c∈orderedComplexChains K n → P (orderedListChainMap (g • ·) c)=P c)
    (g : G) (c : OrderedListChain V) :
    affineExtendCell K n P (orderedListChainMap (g • ·) c)=affineExtendCell K n P c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a =>
    simp only [orderedListChainMap_single,affineExtendCell,evalListCochain_single,
      List.length_map,affineOrderedWord_smul K hK]
    by_cases h : l.length=n ∧ IsOrderedComplexWord K l
    · have e := hi g (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 h)
      simpa [h,orderedListChainMap_single] using congrArg (a • ·) e
    · simp [h]

/-- The subset of grid slots on one literal coordinate side. -/
def affineGridSideSet {V : Type*} (L q : ℕ) (i : Fin q × Bool) : Set (affineGridCubeSlots L V q) :=
  {v | gridCubeCoordinates L q v i.1 = if i.2 then Fin.last L else 0}

theorem affineGridSide_range {V : Type*} {L q : ℕ}
    {f : affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)} (hf : AffineGridCubeSide L V q f) :
    ∃ j : Fin (q+1)×Bool, ∀ v, f v∈affineGridSideSet L (q+1) j := by
  induction hf with
  | lo q => exact ⟨(Fin.last q,false),fun v => by simp [affineGridSideSet,gridCubeCoordinates,gridEnd]⟩
  | hi q => exact ⟨(Fin.last q,true),fun v => by simp [affineGridSideSet,gridCubeCoordinates,gridEnd]⟩
  | lift f hf ih =>
    obtain ⟨⟨i,s⟩,hi⟩ := ih
    exact ⟨(i.castSucc,s),fun v => by simpa [affineGridSideSet,gridCubeCoordinates] using hi v.1⟩

theorem affineExtendCell_relative {V M : Type*} [AddCommGroup M] (L q n : ℕ)
    [Fintype (affineGridCubeSlots L V q)] (K : PreAbstractSimplicialComplex (affineGridCubeSlots L V q))
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M)
    (hB : ∀j c,c∈orderedComplexChains K n → c∈orderedListSupported _ n (affineGridSideSet L q j) → P c=0) :
    AffineGridCubeRelative L q (affineExtendCell K n P) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro f hf c
    obtain ⟨j,hj⟩ := affineGridSide_range hf
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      classical
      simp only [orderedListChainMap_single,affineExtendCell,evalListCochain_single]
      split_ifs with h
      · rw [hB j _ (Finsupp.single_mem_supported ℤ 1 h)]
        · simp
        · apply Finsupp.single_mem_supported
          refine ⟨h.1,?_⟩
          intro v hv
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
          exact hj w
      · simp
end AsymptoticSierksma
