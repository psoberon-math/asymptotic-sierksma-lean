module
public import AsymptoticSierksma.AffineMixedNaturality
public import AsymptoticSierksma.AffineDiskGridCupBridge
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The simplified-degree moving tuple is the exact actual uniform list
family, in every degree and on lists with repeated vertices as well. -/
theorem affineMovingTupleProduct_list {V:Type*} (p n:ℕ) [Fact p.Prime]
    (label:Fin (n+1)→V→ZMod p) (l:List V) :
    tupleListCochain (2*n+2+1) (affineMovingTupleProduct p n label) l=
      uniformListCup 1 (n+1) (fun j=>carryTupleFactor p (label j)) l := by
  by_cases hl:l.length=2*n+3
  · obtain ⟨c,rfl⟩:=exists_ofFn_of_length l hl
    rw [tupleListCochain_ofFn]
    exact (affineMovingTupleProduct_ofFn p n label c).symm
  · have hl':l.length≠(1+1)*(n+1)+1:=by omega
    simp [tupleListCochain,uniformListCup,hl,hl']

/-- The reference used by the geometric chart construction is literally
the iterated signed-grid suspension used in the disk integration. -/
theorem affineMixedListReference_grid {V:Type*} (p n q L:ℕ) [Fact p.Prime]
    (label:Fin (n+1)→V→ZMod p) (b:Fin (L+1)→ZMod p)
    (w:List (affineGridCubeSlots L V (q+1))) :
    affineMixedListReference p n q
      (fun j v=>label j (gridCubeBase L (q+1) v))
      (fun i v=>b (gridCubeCoordinates L (q+1) v i)) w=
      tupleListCochain ((2*n+2)+(q+1)+1)
        (affineGridCubeSuspension b (affineMovingTupleProduct p n label) (q+1)) w := by
  rw [affineGridCubeSuspension_eq_cup]
  unfold affineMixedListReference
  congr 1
  funext c
  unfold tupleCup affineGridBaseCochain affineGridCoordinateCochain
  apply congrArg₂ (·*·)
  · exact (affineMovingTupleProduct_map p n label (gridCubeBase L (q+1))
      (tupleSegment c 0 (2*n+2) (by omega))).symm
  · rfl

end AsymptoticSierksma
