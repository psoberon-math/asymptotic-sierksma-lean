module
public import AsymptoticSierksma.AffineDiskFixedGeometry
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The even endpoint of an actual adjacent grid edge. -/
def gridEvenEndpoint {L : ℕ} (a : Fin L) : Fin (L+1) :=
  ⟨if a.val%2=0 then a.val else a.val+1,by split <;> omega⟩

/-- The odd endpoint of that same edge. -/
def gridOddEndpoint {L : ℕ} (a : Fin L) : Fin (L+1) :=
  ⟨if a.val%2=0 then a.val+1 else a.val,by split <;> omega⟩

@[simp] theorem gridEvenEndpoint_parity {L : ℕ} (a : Fin L) :
    (gridEvenEndpoint a).val%2=0 := by
  simp only [gridEvenEndpoint]
  split <;> omega

@[simp] theorem gridOddEndpoint_parity {L : ℕ} (a : Fin L) :
    (gridOddEndpoint a).val%2=1 := by
  simp only [gridOddEndpoint]
  split <;> omega

theorem gridEndpoint_bounds {L : ℕ} (a : Fin L) :
    a.val≤(gridEvenEndpoint a).val ∧ (gridEvenEndpoint a).val≤a.val+1 ∧
    a.val≤(gridOddEndpoint a).val ∧ (gridOddEndpoint a).val≤a.val+1 := by
  simp only [gridEvenEndpoint,gridOddEndpoint]
  split <;> omega

/-- A corner of one fine cube; membership chooses the odd endpoint. -/
def gridCorner {L q : ℕ} (a : Fin q→Fin L) (s : Finset (Fin q)) :
    Fin q→Fin (L+1) := fun i => if i∈s then gridOddEndpoint (a i) else gridEvenEndpoint (a i)

/-- A single rank on the whole grid, independent of the incident fine cube. -/
def gridRank {L q : ℕ} (v : Fin q→Fin (L+1)) : ℕ := ∑i,(v i).val%2

theorem gridRank_le {L q : ℕ} (v : Fin q→Fin (L+1)) : gridRank v≤q := by
  calc
    _ ≤ ∑_i:Fin q,1 := Finset.sum_le_sum (fun i _=>by omega)
    _ = q := by simp

@[simp] theorem gridCorner_rank {L q : ℕ} (a : Fin q→Fin L) (s : Finset (Fin q)) :
    gridRank (gridCorner a s)=s.card := by
  classical
  have h (i : Fin q) : (gridCorner a s i).val%2 = if i∈s then 1 else 0 := by
    by_cases hi : i∈s <;> simp [gridCorner,hi]
  simp only [gridRank,h]
  simp

/-- The initial segment of a coordinate permutation. -/
def gridPathSubset {q : ℕ} (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => (σ.symm i).val<t.val)

@[simp] theorem gridPathSubset_card {q : ℕ} (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) :
    (gridPathSubset σ t).card=t.val := by
  classical
  have h := Fintype.card_congr (σ.symm.subtypeEquiv (fun i => Iff.rfl) :
    {i:Fin q //(σ.symm i).val<t.val} ≃ {i:Fin q //i.val<t.val})
  rw [Fintype.card_subtype,Fintype.card_subtype] at h
  change (gridPathSubset σ t).card=_ at h
  rw [h]
  have he : {i:Fin q //i.val<t.val} ≃ Fin t.val := {
    toFun := fun i=>⟨i.val.val,i.property⟩
    invFun := fun i=>⟨⟨i.val,by omega⟩,i.isLt⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_congr he

/-- Actual staircase vertices in a fine grid cube, with alternating edge directions. -/
def gridPathVertex {L q : ℕ} (a : Fin q→Fin L) (σ : Equiv.Perm (Fin q))
    (t : Fin (q+1)) : Fin q→Fin (L+1) := gridCorner a (gridPathSubset σ t)

@[simp] theorem gridPathVertex_rank {L q : ℕ} (a : Fin q→Fin L)
    (σ : Equiv.Perm (Fin q)) (t : Fin (q+1)) : gridRank (gridPathVertex a σ t)=t.val := by
  simp [gridPathVertex]

theorem gridPathVertex_injective {L q : ℕ} (a : Fin q→Fin L)
    (σ : Equiv.Perm (Fin q)) : Function.Injective (gridPathVertex a σ) := by
  intro s t h
  apply Fin.ext
  simpa only [gridPathVertex_rank] using congrArg gridRank h

/-- Centered physical coordinates of the whole fine grid. -/
def gridPoint {L q : ℕ} (v : Fin q→Fin (L+1)) (i : Fin q) : ℝ :=
  2*(v i).val/L-1

theorem gridPoint_coordinate_bounds {L q : ℕ} (hL : 0<L)
    (v : Fin q→Fin (L+1)) (i : Fin q) : -1≤gridPoint v i ∧ gridPoint v i≤1 := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hv0 : (0:ℝ)≤(v i).val := Nat.cast_nonneg _
  have hvL : ((v i).val:ℝ)≤L := by exact_mod_cast (Nat.le_of_lt_succ (v i).isLt)
  unfold gridPoint
  constructor
  · linarith [div_nonneg (by positivity : (0:ℝ)≤2*(v i).val) hLp.le]
  · have h := (div_le_iff₀ hLp).mpr (show (2:ℝ)*(v i).val≤2*L by linarith)
    linarith

/-- Fine-cube vertices are at most one mesh step apart in every coordinate. -/
theorem gridCorner_coordinate_dist {L q : ℕ} (hL : 0<L) (a : Fin q→Fin L)
    (s t : Finset (Fin q)) (i : Fin q) :
    dist (gridPoint (gridCorner a s) i) (gridPoint (gridCorner a t) i)≤2/L := by
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hs : (a i).val≤(gridCorner a s i).val ∧ (gridCorner a s i).val≤(a i).val+1 := by
    unfold gridCorner
    split
    · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
    · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩
  have ht : (a i).val≤(gridCorner a t i).val ∧ (gridCorner a t i).val≤(a i).val+1 := by
    unfold gridCorner
    split
    · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
    · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩
  have hst : ((gridCorner a s i).val:ℝ)≤(gridCorner a t i).val+1 := by
    exact_mod_cast (show (gridCorner a s i).val≤(gridCorner a t i).val+1 by omega)
  have hts : ((gridCorner a t i).val:ℝ)≤(gridCorner a s i).val+1 := by
    exact_mod_cast (show (gridCorner a t i).val≤(gridCorner a s i).val+1 by omega)
  have habs : |((gridCorner a s i).val:ℝ)-(gridCorner a t i).val|≤1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,show gridPoint (gridCorner a s) i-gridPoint (gridCorner a t) i =
    (2/(L:ℝ))*((gridCorner a s i).val-(gridCorner a t i).val) by unfold gridPoint;ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2/(L:ℝ))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : (0:ℝ)≤2/(L:ℝ))

end AsymptoticSierksma
