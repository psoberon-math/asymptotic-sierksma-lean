module
public import AsymptoticSierksma.AffineDiskGridSupport
public import AsymptoticSierksma.AffineDiskPathRecognition
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The base-index projection of one ordinary prism staircase. -/
def gridPrismBaseIndex {n : ℕ} (j : Fin (n+1)) (t : Fin (n+2)) : Fin (n+1) :=
  if h : t.val≤j.val then ⟨t.val,by omega⟩ else ⟨t.val-1,by omega⟩

@[simp] theorem gridPrismBaseIndex_zero {n : ℕ} (j : Fin (n+1)) : gridPrismBaseIndex j 0=0 := by
  simp [gridPrismBaseIndex]

@[simp] theorem gridPrismBaseIndex_last {n : ℕ} (j : Fin (n+1)) :
    gridPrismBaseIndex j (Fin.last (n+1))=Fin.last n := by
  apply Fin.ext
  simp [gridPrismBaseIndex,show ¬n+1≤j.val by omega]

theorem gridPrismBaseIndex_step {n : ℕ} (j : Fin (n+1)) (i : Fin (n+1)) :
    gridPrismBaseIndex j i.succ=gridPrismBaseIndex j i.castSucc ∨
      ∃k:Fin n,gridPrismBaseIndex j i.castSucc=k.castSucc ∧
        gridPrismBaseIndex j i.succ=k.succ := by
  by_cases hij : i.val<j.val
  · right
    refine ⟨⟨i.val,by omega⟩,?_,?_⟩ <;> apply Fin.ext <;>
      simp [gridPrismBaseIndex,show i.val≤j.val by omega,show i.val+1≤j.val by omega]
  · by_cases he : i.val=j.val
    · left
      apply Fin.ext
      simp [gridPrismBaseIndex,he]
    · right
      refine ⟨⟨i.val-1,by omega⟩,?_,?_⟩ <;> apply Fin.ext <;>
        simp [gridPrismBaseIndex,show ¬i.val≤j.val by omega,
          show ¬i.val+1≤j.val by omega] <;> omega

theorem intervalPrism_fst {V : Type*} {n : ℕ} (u : Fin (n+1)→V)
    (j : Fin (n+1)) (t : Fin (n+2)) :
    (affineIntervalPrismVertex u j t).1=u (gridPrismBaseIndex j t) := by
  unfold affineIntervalPrismVertex gridPrismBaseIndex
  split <;> rfl

/-- The actual base indices along each generated prism simplex start at0,
end at m, and either stay put or advance by exactly one at each step. -/
theorem GridPrismTuple_base_indices {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃ρ:Fin (m+q+1)→Fin (m+1),
      (∀j,gridCubeBase L q (w j)=x (ρ j)) ∧ ρ 0=0 ∧ ρ (Fin.last (m+q))=Fin.last m ∧
      ∀i:Fin (m+q),(ρ i.succ).val=(ρ i.castSucc).val ∨
        (ρ i.succ).val=(ρ i.castSucc).val+1 := by
  induction q with
  | zero =>
    subst w
    exact ⟨id,fun _=>rfl,rfl,rfl,fun _=>Or.inr rfl⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    obtain ⟨ρ,hρ,hzero,hlast,hstep⟩ := ih hu
    refine ⟨ρ ∘ gridPrismBaseIndex j,?_,?_,?_,?_⟩
    · intro t
      change gridCubeBase L q (affineIntervalPrismVertex u j t).1=x (ρ (gridPrismBaseIndex j t))
      rw [intervalPrism_fst,hρ]
    · simpa only [Function.comp_apply,gridPrismBaseIndex_zero] using hzero
    · change ρ (gridPrismBaseIndex j (Fin.last ((m+q)+1)))=Fin.last m
      rw [gridPrismBaseIndex_last]
      exact hlast
    · intro i
      rcases gridPrismBaseIndex_step j i with h | ⟨k,hk,hk'⟩
      · left
        simp only [Function.comp_apply,h]
      · simpa only [Function.comp_apply,hk,hk'] using hstep k

/-- Every actual supported prism tuple determines one of exactly the
manuscript's subset-valued step orders; its base colors are the given word
read at that order's prefix counts. -/
theorem GridPrismTuple_stepOrder {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃o:AffineDiskStepOrder (m+q) m,
      ∀j,gridCubeBase L q (w j)=x (affineDiskInputPosition o j) := by
  obtain ⟨ρ,hρ,hzero,hlast,hstep⟩ := GridPrismTuple_base_indices hw
  obtain ⟨o,ho⟩ := exists_affineDiskStepOrder_of_unit_path ρ hzero hlast hstep
  exact ⟨o,fun j=>by rw [ho];exact hρ j⟩

/-- One actual adjacent grid cube contains all disk coordinates of a
supported prism simplex, independent of its base word. -/
theorem GridPrismTuple_cell_bounds {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) :
    ∃a:Fin q→Fin L,∀t i,
      (a i).val≤(gridCubeCoordinates L q (w t) i).val ∧
        (gridCubeCoordinates L q (w t) i).val≤(a i).val+1 := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun _ i=>Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    obtain ⟨b,hb⟩ := ih hu
    refine ⟨Fin.snoc b a,?_⟩
    intro t i
    refine Fin.lastCases ?_ (fun i=>?_) i
    · simp only [gridCubeCoordinates,Fin.snoc_last,Function.comp_apply]
      change a.val≤(gridEdgeMap a (affineIntervalPrismVertex u j t).2).val ∧
        (gridEdgeMap a (affineIntervalPrismVertex u j t).2).val≤a.val+1
      by_cases ht : t.val≤j.val
      · simpa [affineIntervalPrismVertex,ht,gridEdgeMap] using
          (show a.val≤(gridEvenEndpoint a).val ∧ (gridEvenEndpoint a).val≤a.val+1 from
            ⟨(gridEndpoint_bounds a).1,(gridEndpoint_bounds a).2.1⟩)
      · simpa [affineIntervalPrismVertex,ht,gridEdgeMap] using
          (show a.val≤(gridOddEndpoint a).val ∧ (gridOddEndpoint a).val≤a.val+1 from
            ⟨(gridEndpoint_bounds a).2.2.1,(gridEndpoint_bounds a).2.2.2⟩)
    · simp only [gridCubeCoordinates,Fin.snoc_castSucc,Function.comp_apply]
      change (b i).val≤(gridCubeCoordinates L q (affineIntervalPrismVertex u j t).1 i).val ∧
        (gridCubeCoordinates L q (affineIntervalPrismVertex u j t).1 i).val≤(b i).val+1
      rw [intervalPrism_fst]
      exact hb _ i

end AsymptoticSierksma
