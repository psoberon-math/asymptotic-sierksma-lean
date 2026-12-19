module
public import AsymptoticSierksma.ZeroFreeComplex
public import Mathlib.Topology.Order.Lattice

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (B C : Type*) [Fintype B] [Fintype C] [Nonempty C]

/-- Barycentric realization of the finite join of boundaries of color simplices. -/
abbrev BoundaryJoinRealization := {z : RealSimplex (B × C) // ∀ b, ∃ c, z.val (b,c) = 0}

def blockMinimum (g : C → B → ℝ) (b : B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c => g c b)

def boundaryOffset (g : C → B → ℝ) (bc : B × C) : ℝ :=
  g bc.2 bc.1 - blockMinimum B C g bc.1

def boundaryTotal (g : C → B → ℝ) : ℝ := ∑ bc, boundaryOffset B C g bc

theorem boundaryOffset_nonneg (g : C → B → ℝ) (bc : B × C) :
    0 ≤ boundaryOffset B C g bc := by
  apply sub_nonneg.mpr
  exact Finset.inf'_le _ (Finset.mem_univ bc.2)

theorem boundaryTotal_pos (g : C → B → ℝ) (hg : centerValues C B g ≠ 0) :
    0 < boundaryTotal B C g := by
  have hn : 0 ≤ boundaryTotal B C g := Finset.sum_nonneg
    (fun bc _ => boundaryOffset_nonneg B C g bc)
  apply lt_of_le_of_ne hn
  intro hz
  apply hg
  apply (centerValues_eq_zero_iff C B g).mpr
  have hall : ∀ bc, boundaryOffset B C g bc = 0 := by
    exact fun bc => (Finset.sum_eq_zero_iff_of_nonneg
      (fun bc _ => boundaryOffset_nonneg B C g bc)).mp hz.symm bc (Finset.mem_univ bc)
  intro c d
  funext b
  have hc := hall (b,c)
  have hd := hall (b,d)
  change g c b - blockMinimum B C g b = 0 at hc
  change g d b - blockMinimum B C g b = 0 at hd
  linarith

/-- Direct normalization into the explicit finite free target. This avoids
any sphere or bundle identification: subtract each block minimum and normalize. -/
def boundaryNormalization (g : C → B → ℝ) (hg : centerValues C B g ≠ 0) :
    BoundaryJoinRealization B C :=
  ⟨⟨fun bc => boundaryOffset B C g bc / boundaryTotal B C g, by
    constructor
    · intro bc
      exact div_nonneg (boundaryOffset_nonneg B C g bc) (boundaryTotal_pos B C g hg).le
    · rw [← Finset.sum_div]
      exact div_self (boundaryTotal_pos B C g hg).ne'⟩, by
    intro b
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun c => g c b)
    refine ⟨c, ?_⟩
    change (g c b - blockMinimum B C g b) / boundaryTotal B C g = 0
    rw [show blockMinimum B C g b = g c b from hc, sub_self, zero_div]⟩

@[fun_prop]
theorem continuous_blockMinimum (b : B) : Continuous (fun g : C → B → ℝ => blockMinimum B C g b) := by
  apply Continuous.finset_inf'_apply
  intro c hc
  exact (continuous_apply b).comp (continuous_apply c)

@[fun_prop]
theorem continuous_boundaryOffset (bc : B × C) :
    Continuous (fun g : C → B → ℝ => boundaryOffset B C g bc) := by
  unfold boundaryOffset
  have h1 : Continuous (fun g : C → B → ℝ => g bc.2 bc.1) := by fun_prop
  exact h1.sub (continuous_blockMinimum B C bc.1)

@[fun_prop]
theorem continuous_boundaryTotal : Continuous (boundaryTotal B C) := by
  unfold boundaryTotal
  exact continuous_finset_sum _ (fun bc _ => continuous_boundaryOffset B C bc)

/-- The normalization is continuous on all nonconstant color arrays. -/
theorem continuous_boundaryNormalization :
    Continuous (fun g : {g : C → B → ℝ // centerValues C B g ≠ 0} =>
      boundaryNormalization B C g.val g.property) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro bc
  change Continuous (fun g : {g : C → B → ℝ // centerValues C B g ≠ 0} =>
    boundaryOffset B C g.val bc / boundaryTotal B C g.val)
  exact ((continuous_boundaryOffset B C bc).comp continuous_subtype_val).div
    ((continuous_boundaryTotal B C).comp continuous_subtype_val)
    (fun g => (boundaryTotal_pos B C g.val g.property).ne')

/-- Centering commutes with every color relabeling. -/
theorem centerValues_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) :
    centerValues C B (fun c => g (e.symm c)) =
      fun c => centerValues C B g (e.symm c) := by
  funext c b
  simp only [centerValues]
  rw [e.symm.sum_comp (fun c => g c b)]

/-- Finite block minima are unchanged by color permutations. -/
theorem blockMinimum_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) (b : B) :
    blockMinimum B C (fun c => g (e.symm c)) b = blockMinimum B C g b := by
  unfold blockMinimum
  apply le_antisymm
  · apply Finset.le_inf'
    intro c hc
    have h := Finset.inf'_le (fun c => g (e.symm c) b) (Finset.mem_univ (e c))
    simp only [Equiv.symm_apply_apply] at h
    exact h
  · apply Finset.le_inf'
    intro c hc
    exact Finset.inf'_le _ (Finset.mem_univ (e.symm c))

theorem boundaryOffset_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) (bc : B × C) :
    boundaryOffset B C (fun c => g (e.symm c)) bc =
      boundaryOffset B C g (bc.1,e.symm bc.2) := by
  simp only [boundaryOffset, blockMinimum_colorPermutation]

theorem boundaryTotal_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ) :
    boundaryTotal B C (fun c => g (e.symm c)) = boundaryTotal B C g := by
  simp only [boundaryTotal, Fintype.sum_prod_type, boundaryOffset_colorPermutation]
  apply Finset.sum_congr rfl
  intro b hb
  exact e.symm.sum_comp (fun c => boundaryOffset B C g (b,c))

/-- Pointwise equivariance of the direct finite-target normalization. -/
theorem boundaryNormalization_colorPermutation (e : Equiv.Perm C) (g : C → B → ℝ)
    (hg : centerValues C B g ≠ 0)
    (he : centerValues C B (fun c => g (e.symm c)) ≠ 0) (bc : B × C) :
    (boundaryNormalization B C (fun c => g (e.symm c)) he).val.val bc =
      (boundaryNormalization B C g hg).val.val (bc.1,e.symm bc.2) := by
  simp only [boundaryNormalization, boundaryOffset_colorPermutation,
    boundaryTotal_colorPermutation]

variable (I D : Type*) [Fintype I] [Fintype D] [Nonempty I]

/-- The actual test map on the closed zero-free subcomplex lands continuously
in the finite join of color-simplex boundaries. -/
def zeroFreeTargetMap (f : RealSimplex I → D → ℝ)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    BoundaryJoinRealization (Option D) C :=
  boundaryNormalization (Option D) C (deletedJoinTestValues I C D f z.val)
    (testMap_ne_zero_on_zeroFreeRealization I C f z.property)

theorem continuous_zeroFreeTargetMap (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (zeroFreeTargetMap C I D f) := by
  have hv : Continuous (fun z : {z : DeletedJoin I C // InZeroFreeRealization I C f z} =>
      (⟨deletedJoinTestValues I C D f z.val,
        testMap_ne_zero_on_zeroFreeRealization I C f z.property⟩ :
          {g : C → Option D → ℝ // centerValues C (Option D) g ≠ 0})) :=
    ((continuous_deletedJoinTestValues I C D f hf).comp continuous_subtype_val).subtype_mk _
  exact (continuous_boundaryNormalization (Option D) C).comp hv

end AsymptoticSierksma
