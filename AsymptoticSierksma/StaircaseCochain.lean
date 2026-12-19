module

public import AsymptoticSierksma.StaircaseBoundary
public import AsymptoticSierksma.StaircaseSubdivision

/-! The signed staircase cochain-map identity. It holds for every vertex map
and every cochain, and hence for the manuscript's summed-position color map. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {V M : Type*} [AddCommGroup M]

/-- The actual alternating deletion differential on ordered vertex lists. -/
def listCoboundary (u : List V → M) (v : List V) : M :=
  ∑ t : Fin v.length, (-1 : ℤ)^t.val • u (v.eraseIdx t.val)

/-- Evaluate a cochain on the signed subdivision of one product cell. -/
def staircaseListPullback (n : I → ℕ) (g : (I → ℕ) → V) (u : List V → M) : M :=
  ∑ l : StaircaseList n, staircaseListSign l.val •
    u ((listStaircaseVertices l.val).map g)

/-- Signed subdivision commutes with the differential, with the genuine
Koszul product signs and all `n a+1` faces of each positive-dimensional factor. -/
theorem staircase_pullback_coboundary (n : I → ℕ) (hN : 0 < ∑ i, n i)
    (g : (I → ℕ) → V) (u : List V → M) :
    staircaseListPullback n g (listCoboundary u) =
      ∑ a : {i : I // 0 < n i}, ∑ j : Fin (n a.val+1),
        (-1 : ℤ)^((∑ i ∈ Finset.univ.filter (fun i => i<a.val), n i)+j.val) •
          staircaseListPullback (Function.update n a.val (n a.val-1))
            (g ∘ skipCoordinate a.val j.val) u := by
  have hl (l : StaircaseList n) :
      staircaseListSign l.val • listCoboundary u ((listStaircaseVertices l.val).map g) =
        ∑ t : Fin (l.val.length+1), (staircaseListSign l.val * (-1 : ℤ)^t.val) •
          u (((listStaircaseVertices l.val).eraseIdx t.val).map g) := by
    rw [listCoboundary, Finset.smul_sum]
    apply Fintype.sum_equiv (finCongr (by simp))
    intro t
    simp only [List.eraseIdx_map, smul_smul]
    rfl
  change (∑ l : StaircaseList n, _) = _
  simp_rw [hl]
  rw [staircase_lattice_boundary_evaluate n hN (fun v => u (v.map g))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [staircaseListPullback, Finset.smul_sum, smul_smul, List.map_map]

end AsymptoticSierksma
