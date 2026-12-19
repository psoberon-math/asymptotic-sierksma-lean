module
public import AsymptoticSierksma.AffineDiskGridSupportPath
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- In an actual prism simplex the disk rank is exactly the complementary
prefix count of the extracted manuscript step order. -/
theorem GridPrismTuple_stepOrder_geometry {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    ∃o:AffineDiskStepOrder (m+q) m,
      (∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j)) ∧
      (∀j,gridRank (gridCubeCoordinates L q (w j))=(affineDiskRank o j).val) ∧
      ∃a:Fin q→Fin L,∀j i,
        (a i).val≤(gridCubeCoordinates L q (w j) i).val ∧
          (gridCubeCoordinates L q (w j) i).val≤(a i).val+1 := by
  obtain ⟨o,ho⟩ := GridPrismTuple_stepOrder hw
  refine ⟨o,ho,?_,GridPrismTuple_cell_bounds hw⟩
  intro j
  have hpos := GridPrismTuple_position_rank hw pos hx j
  rw [ho,hx] at hpos
  have hsum := affineDisk_positions_sum o j
  omega

/-- Complete geometric extraction from the support of the actual signed
prism chain: the precise input word, actual step order, disk parity ranks,
and an adjacent grid cube. No simplex count enters this statement. -/
theorem affineGridCubePrism_support_geometry {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→V) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val)
    (l : List (affineGridCubeSlots L V q))
    (hl : l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support) :
    ∃w:Fin (m+q+1)→affineGridCubeSlots L V q,∃o:AffineDiskStepOrder (m+q) m,
      l=List.ofFn w ∧
      (∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j)) ∧
      (∀j,gridRank (gridCubeCoordinates L q (w j))=(affineDiskRank o j).val) ∧
      (∀j,pos (gridCubeBase L q (w j))+gridRank (gridCubeCoordinates L q (w j))=j.val) ∧
      Function.Injective w ∧
      ∃a:Fin q→Fin L,∀j i,
        (a i).val≤(gridCubeCoordinates L q (w j) i).val ∧
          (gridCubeCoordinates L q (w j) i).val≤(a i).val+1 := by
  obtain ⟨w,hw,hlw⟩ := affineGridCubePrism_support_word L q x l hl
  obtain ⟨o,ho,hrank,hcell⟩ := GridPrismTuple_stepOrder_geometry hw pos hx
  exact ⟨w,o,hlw,ho,hrank,GridPrismTuple_position_rank hw pos hx,
    GridPrismTuple_injective hw pos hx,hcell⟩

end AsymptoticSierksma
