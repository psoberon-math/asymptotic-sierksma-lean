module
public import AsymptoticSierksma.AffineDiskGridCube
public import AsymptoticSierksma.AffineDiskGridGeometry
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The base vertex in the literal nested product used by the signed prism. -/
def gridCubeBase (L : ℕ) {V : Type*} : (q : ℕ) → affineGridCubeSlots L V q → V
  | 0 => id
  | q+1 => fun v=>gridCubeBase L q v.1

/-- Flatten the disk coordinates in their order of interval insertion. -/
def gridCubeCoordinates (L : ℕ) {V : Type*} :
    (q : ℕ) → affineGridCubeSlots L V q → Fin q→Fin (L+1)
  | 0 => fun _=>Fin.elim0
  | q+1 => fun v=>Fin.snoc (gridCubeCoordinates L q v.1) v.2

@[simp] theorem gridCubeCoordinates_rank_succ {L q : ℕ} {V : Type*}
    (v : affineGridCubeSlots L V (q+1)) :
    gridRank (gridCubeCoordinates L (q+1) v)=
      gridRank (gridCubeCoordinates L q v.1)+v.2.val%2 := by
  simp [gridCubeCoordinates,gridRank,Fin.sum_univ_castSucc]

/-- An explicit recursive staircase tuple. This records only which real
adjacent grid edge and which ordinary prism insertion generated the tuple. -/
def GridPrismTuple {V : Type*} {m : ℕ} (L : ℕ) (x : Fin (m+1)→V) :
    (q : ℕ) → (Fin (m+q+1)→affineGridCubeSlots L V q) → Prop
  | 0,w => w=x
  | q+1,w => ∃u:Fin (m+q+1)→affineGridCubeSlots L V q,
      GridPrismTuple L x q u ∧ ∃a:Fin L,∃j:Fin (m+q+1),
        w=Prod.map id (gridEdgeMap a) ∘ affineIntervalPrismVertex u j

/-- Every nonzero word in the actual signed grid prism has an explicit
staircase construction. Cancellation can only remove words from this set. -/
theorem affineGridCubePrism_supported {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→V) :
    affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1) ∈
      Finsupp.supported ℤ ℤ {l | ∃w:Fin (m+q+1)→affineGridCubeSlots L V q,
        GridPrismTuple L x q w ∧ l=List.ofFn w} := by
  classical
  induction q with
  | zero => exact Finsupp.single_mem_supported ℤ _ ⟨x,rfl,rfl⟩
  | succ q ih =>
    change affineGridIntervalPrism L _ (affineGridCubePrism L q _)∈_
    apply orderedListMap_mem_of_supported _ _ _ _ ih
    rintro l ⟨u,hu,rfl⟩
    simp only [affineGridIntervalPrism_apply,affinePrismOperator_single,one_smul,
      affinePrismWord_eq_staircase,map_sum,map_smul,orderedListChainMap_single,List.map_ofFn]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Finsupp.single_mem_supported ℤ _ ⟨_,⟨u,hu,a,j,rfl⟩,rfl⟩

/-- Extracting a simplex from a nonzero coefficient uses actual support,
not a formal symbol for a possible geometric cell. -/
theorem affineGridCubePrism_support_word {V : Type*} {m : ℕ}
    (L q : ℕ) (x : Fin (m+1)→V) (l : List (affineGridCubeSlots L V q))
    (hl : l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support) :
    ∃w:Fin (m+q+1)→affineGridCubeSlots L V q,GridPrismTuple L x q w ∧ l=List.ofFn w :=
  (Finsupp.mem_supported ℤ _).mp (affineGridCubePrism_supported L q x) hl

/-- At each vertex of every actually generated staircase, base position
plus the global parity rank is exactly its output position. -/
theorem GridPrismTuple_position_rank {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    ∀j,pos (gridCubeBase L q (w j))+gridRank (gridCubeCoordinates L q (w j))=j.val := by
  induction q with
  | zero =>
    subst w
    intro j
    simpa [gridCubeBase,gridCubeCoordinates,gridRank] using hx j
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    have hu' := ih hu
    intro t
    by_cases ht : t.val≤j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dif_pos ht,Prod.map_apply,
        id_eq,gridCubeBase,gridCubeCoordinates_rank_succ,gridEdgeMap,ite_true,
        gridEvenEndpoint_parity,add_zero]
      exact hu' ⟨t.val,by omega⟩
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dif_neg ht,Prod.map_apply,
        id_eq,gridCubeBase,gridCubeCoordinates_rank_succ,gridEdgeMap,one_ne_zero,ite_false,
        gridOddEndpoint_parity]
      have hh := hu' ⟨t.val-1,by omega⟩
      simp only [Fin.val_mk] at hh
      change pos (gridCubeBase L q (u _)) + (gridRank (gridCubeCoordinates L q (u _))+1)=t.val
      omega

/-- A staircase word based on distinct positions has distinct output vertices. -/
theorem GridPrismTuple_injective {V : Type*} {L m q : ℕ}
    {x : Fin (m+1)→V} {w : Fin (m+q+1)→affineGridCubeSlots L V q}
    (hw : GridPrismTuple L x q w) (pos : V→ℕ) (hx : ∀i,pos (x i)=i.val) :
    Function.Injective w := by
  intro i j h
  have hi := GridPrismTuple_position_rank hw pos hx i
  have hj := GridPrismTuple_position_rank hw pos hx j
  rw [h] at hi
  exact Fin.ext (hi.symm.trans hj)

end AsymptoticSierksma
