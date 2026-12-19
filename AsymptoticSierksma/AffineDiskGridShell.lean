module
public import AsymptoticSierksma.AffineDiskGridGeometry

/-! A concrete outer grid shell with even offset. The inner grid is translated
by two lattice units, preserving the global parity rank. Every simplex meeting
the shell clamps into a single proper boundary side; its inner product vertices
therefore omit an actual original output position. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

def gridEvenEmbed {L q : ℕ} (v : Fin q → Fin (L+1)) : Fin q → Fin (L+5) :=
  fun i => ⟨(v i).val+2,by omega⟩

def gridEvenClamp {L q : ℕ} (v : Fin q → Fin (L+5)) : Fin q → Fin (L+1) :=
  fun i => ⟨min L ((v i).val-2),by omega⟩

def GridInnerVertex {L q : ℕ} (v : Fin q → Fin (L+5)) : Prop :=
  ∀ i, 2 ≤ (v i).val ∧ (v i).val ≤ L+2

@[simp] theorem gridEvenClamp_embed {L q : ℕ} (v : Fin q → Fin (L+1)) :
    gridEvenClamp (gridEvenEmbed v) = v := by
  funext i
  apply Fin.ext
  simp only [gridEvenClamp,gridEvenEmbed]
  omega

theorem gridEvenEmbed_clamp {L q : ℕ} (v : Fin q → Fin (L+5)) (hv : GridInnerVertex v) :
    gridEvenEmbed (gridEvenClamp v) = v := by
  funext i
  apply Fin.ext
  have hi := hv i
  simp only [gridEvenClamp,gridEvenEmbed]
  omega

@[simp] theorem gridRank_evenEmbed {L q : ℕ} (v : Fin q → Fin (L+1)) :
    gridRank (gridEvenEmbed v) = gridRank v := by
  unfold gridRank
  apply Finset.sum_congr rfl
  intro i _
  simp [gridEvenEmbed,Nat.add_mod]

theorem gridRank_evenClamp_of_inner {L q : ℕ} (v : Fin q → Fin (L+5))
    (hv : GridInnerVertex v) : gridRank (gridEvenClamp v) = gridRank v := by
  rw [← gridRank_evenEmbed,gridEvenEmbed_clamp v hv]

/-- Every vertex of a grid simplex lies in the same literal adjacent cube. -/
theorem gridComplex_coordinate_bounds {L q : ℕ} (t : Finset (Fin q → Fin (L+1)))
    (ht : t ∈ gridComplex L q) :
    ∃ a : Fin q → Fin L, ∀ v ∈ t, ∀ i, (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1 := by
  obtain ⟨a,σ,hsub⟩ := ht.2
  refine ⟨a,?_⟩
  intro v hv i
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  unfold gridPathVertex gridCorner
  split
  · exact ⟨(gridEndpoint_bounds (a i)).2.2.1,(gridEndpoint_bounds (a i)).2.2.2⟩
  · exact ⟨(gridEndpoint_bounds (a i)).1,(gridEndpoint_bounds (a i)).2.1⟩

/-- One outside vertex forces the entire clamped simplex onto one common
inner-cube boundary side, including all its inside and outside vertices. -/
theorem gridEvenClamp_shell_boundary_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    GridBoundaryFace (t.image gridEvenClamp) := by
  classical
  obtain ⟨a,ha⟩ := hcell
  obtain ⟨u,hu,hou⟩ := hout
  simp only [GridInnerVertex,not_forall,not_and_or,not_le] at hou
  obtain ⟨i,hi⟩ := hou
  have hui := ha u hu i
  refine ⟨i,?_⟩
  rcases hi with hlo | hhi
  · left
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hvi := ha v hv i
    change min L ((v i).val-2) = 0
    omega
  · right
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hvi := ha v hv i
    change min L ((v i).val-2) = L
    omega

theorem gridEvenClamp_shell_boundary {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) : GridBoundaryFace (t.image gridEvenClamp) :=
  gridEvenClamp_shell_boundary_of_bounds t (gridComplex_coordinate_bounds t ht) hout

/-- The full extended-grid rank omits an extreme value on all inner vertices
of a shell simplex. No rank of a clamped outside vertex is used. -/
theorem gridShell_inner_rank_extreme_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    (∀ v ∈ t, GridInnerVertex v → gridRank v < q) ∨
      (∀ v ∈ t, GridInnerVertex v → 0 < gridRank v) := by
  classical
  have h := gridBoundary_rank_extreme (t.image gridEvenClamp)
    (gridEvenClamp_shell_boundary_of_bounds t hcell hout)
  rcases h with h | h
  · left
    intro v hv hin
    have hh := h (gridEvenClamp v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    rwa [gridRank_evenClamp_of_inner v hin] at hh
  · right
    intro v hv hin
    have hh := h (gridEvenClamp v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    rwa [gridRank_evenClamp_of_inner v hin] at hh

theorem gridShell_inner_rank_extreme {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    (∀ v ∈ t, GridInnerVertex v → gridRank v < q) ∨
      (∀ v ∈ t, GridInnerVertex v → 0 < gridRank v) :=
  gridShell_inner_rank_extreme_of_bounds t (gridComplex_coordinate_bounds t ht) hout

/-- Actual output positions `input position + full grid rank` miss a common
original label on the entire inner part of each mixed shell product simplex. -/
theorem gridShell_inner_output_missing_of_bounds {L q : ℕ} (m : ℕ)
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    ∃ j₀ : Fin (m+q+1), ∀ (i : Fin (m+1)) (v), v ∈ t → GridInnerVertex v →
      i.val + gridRank v ≠ j₀.val := by
  rcases gridShell_inner_rank_extreme_of_bounds t hcell hout with h | h
  · refine ⟨Fin.last (m+q),?_⟩
    intro i v hv hin
    have hh := h v hv hin
    have hi := i.isLt
    simp only [Fin.val_last]
    omega
  · refine ⟨0,?_⟩
    intro i v hv hin
    have hh := h v hv hin
    simp only [Fin.val_zero]
    omega

theorem gridShell_inner_output_missing {L q : ℕ} (m : ℕ)
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (hout : ∃ v ∈ t, ¬ GridInnerVertex v) :
    ∃ j₀ : Fin (m+q+1), ∀ (i : Fin (m+1)) (v), v ∈ t → GridInnerVertex v →
      i.val + gridRank v ≠ j₀.val :=
  gridShell_inner_output_missing_of_bounds m t (gridComplex_coordinate_bounds t ht) hout

/-- Clamping is nonexpansive on the integer coordinates of one adjacent cube. -/
theorem gridEvenClamp_coordinate_step_of_bounds {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1)
    (v w : Fin q → Fin (L+5)) (hv : v ∈ t) (hw : w ∈ t) (i : Fin q) :
    (gridEvenClamp v i).val ≤ (gridEvenClamp w i).val+1 ∧
      (gridEvenClamp w i).val ≤ (gridEvenClamp v i).val+1 := by
  obtain ⟨a,ha⟩ := hcell
  have hvi := ha v hv i
  have hwi := ha w hw i
  simp only [gridEvenClamp]
  omega

theorem gridEvenClamp_coordinate_step {L q : ℕ}
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q)
    (v w : Fin q → Fin (L+5)) (hv : v ∈ t) (hw : w ∈ t) (i : Fin q) :
    (gridEvenClamp v i).val ≤ (gridEvenClamp w i).val+1 ∧
      (gridEvenClamp w i).val ≤ (gridEvenClamp v i).val+1 :=
  gridEvenClamp_coordinate_step_of_bounds t (gridComplex_coordinate_bounds t ht) v w hv hw i

/-- The clamped shell simplex has the same mesh bound as an inner grid cell,
even when its clamped vertices repeat or do not fill an inner top simplex. -/
theorem gridEvenClamp_mesh_of_bounds {L q : ℕ} (hL : 0 < L)
    (t : Finset (Fin q → Fin (L+5)))
    (hcell : ∃ a : Fin q → Fin (L+4), ∀ v ∈ t, ∀ i,
      (a i).val ≤ (v i).val ∧ (v i).val ≤ (a i).val+1) :
    Metric.diam (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
      Set (Fin q → Fin (L+1)))) ≤ 2/L := by
  classical
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  obtain ⟨u₀,hu₀,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v₀,hv₀,rfl⟩ := Finset.mem_image.mp hv
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 2/L)).mpr
  intro i
  obtain ⟨huv,hvu⟩ := gridEvenClamp_coordinate_step_of_bounds t hcell u₀ v₀ hu₀ hv₀ i
  have huv' : ((gridEvenClamp u₀ i).val:ℝ) ≤ (gridEvenClamp v₀ i).val+1 := by exact_mod_cast huv
  have hvu' : ((gridEvenClamp v₀ i).val:ℝ) ≤ (gridEvenClamp u₀ i).val+1 := by exact_mod_cast hvu
  have habs : |((gridEvenClamp u₀ i).val:ℝ)-(gridEvenClamp v₀ i).val| ≤ 1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,show gridPoint (gridEvenClamp u₀) i-gridPoint (gridEvenClamp v₀) i =
    (2/(L:ℝ))*((gridEvenClamp u₀ i).val-(gridEvenClamp v₀ i).val) by unfold gridPoint; ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/(L:ℝ))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : (0:ℝ) ≤ 2/(L:ℝ))

theorem gridEvenClamp_mesh {L q : ℕ} (hL : 0 < L)
    (t : Finset (Fin q → Fin (L+5))) (ht : t ∈ gridComplex (L+4) q) :
    Metric.diam (gridPoint '' ((t.image gridEvenClamp : Finset (Fin q → Fin (L+1))) :
      Set (Fin q → Fin (L+1)))) ≤ 2/L :=
  gridEvenClamp_mesh_of_bounds hL t (gridComplex_coordinate_bounds t ht)

end AsymptoticSierksma
