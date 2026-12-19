module
public import AsymptoticSierksma.AffineDiskGridSupport
public import AsymptoticSierksma.AffineDiskFixedLabels
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F] {L m : ℕ}

/-- Pull back the moving factor to the actual nested grid-product vertices. -/
def affineGridBaseCochain (q : ℕ) (u : TupleCochain F V m) :
    TupleCochain F (affineGridCubeSlots L V q) m :=
  fun c=>u (fun i=>gridCubeBase L q (c i))

/-- The fixed reference on the same vertices, with the insertion order of
the actual signed grid prism. -/
def affineGridCoordinateCochain (q : ℕ) (b : Fin (L+1)→F) :
    TupleCochain F (affineGridCubeSlots L V q) q :=
  affineCoordinateCup q (fun i v=>b (gridCubeCoordinates L q v i))

/-- An exact pointwise formula for every tuple, including all degenerate
tuples, for the iterated interval suspension. -/
theorem affineGridCubeSuspension_eq_prod (b : Fin (L+1)→F) (u : TupleCochain F V m)
    (q : ℕ) (c : Fin (m+q+1)→affineGridCubeSlots L V q) :
    affineGridCubeSuspension b u q c=
      u (fun i=>gridCubeBase L q (c ⟨i.val,by omega⟩)) *
      ∏j:Fin q,
        (b (gridCubeCoordinates L q (c ⟨m+j.val+1,by omega⟩) j)-
         b (gridCubeCoordinates L q (c ⟨m+j.val,by omega⟩) j)) := by
  induction q with
  | zero => simp [affineGridCubeSuspension,gridCubeBase]
  | succ q ih =>
    rw [affineGridCubeSuspension,affineGridSuspension,ih,Fin.prod_univ_castSucc]
    simp only [gridCubeBase,gridCubeCoordinates,Fin.snoc_castSucc,Fin.snoc_last,
      Fin.val_castSucc,Fin.val_last,Fin.val_castSucc,mul_assoc]
    rfl

/-- The actual iterated suspension is precisely the single mixed AW cup
used in the geometric relative primitive, in every dimension including q=0. -/
theorem affineGridCubeSuspension_eq_cup (b : Fin (L+1)→F) (u : TupleCochain F V m)
    (q : ℕ) :
    affineGridCubeSuspension b u q=
      tupleCup (affineGridBaseCochain (L:=L) q u) (affineGridCoordinateCochain (V:=V) q b) := by
  funext c
  rw [affineGridCubeSuspension_eq_prod]
  unfold tupleCup affineGridBaseCochain affineGridCoordinateCochain affineCoordinateCup
  apply congrArg₂ (·*·)
  · congr 1
    funext i
    apply congrArg (gridCubeBase L q)
    apply congrArg c
    apply Fin.ext
    simp
  · apply Finset.prod_congr rfl
    intro j hj
    congr 2

/-- Equality of actual list cochains, with the same degree filter on every
word. This can be substituted directly into the signed-grid slant formula. -/
theorem affineGridCubeSuspension_list_eq_cup (b : Fin (L+1)→F)
    (u : TupleCochain F V m) (q : ℕ) (l : List (affineGridCubeSlots L V q)) :
    tupleListCochain (m+q+1) (affineGridCubeSuspension b u q) l=
      tupleListCochain (m+q+1)
        (tupleCup (affineGridBaseCochain (L:=L) q u) (affineGridCoordinateCochain (V:=V) q b)) l := by
  rw [affineGridCubeSuspension_eq_cup]

end AsymptoticSierksma
