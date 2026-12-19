module
public import AsymptoticSierksma.ClusterModel

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Restore the omitted zeroth coordinate of an affine barycentric vector. -/
def clusterFullCoords (d : ℕ) (x : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.cases (1 - ∑ k, x k) x

@[simp] theorem clusterFullCoords_sum (d : ℕ) (x : Fin d → ℝ) :
    ∑ i, clusterFullCoords d x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [clusterFullCoords]

/-- The sum-one hyperplane in barycentric coordinates is real d-space. -/
def clusterChartEquiv (d : ℕ) :
    (Fin d → ℝ) ≃ {v : Fin (d+1) → ℝ // ∑ i, v i = 1} where
  toFun x := ⟨clusterFullCoords d x, clusterFullCoords_sum d x⟩
  invFun v k := v.val k.succ
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun k => rfl) i
    have h := v.property
    rw [Fin.sum_univ_succ] at h
    change 1 - ∑ k : Fin d, v.val k.succ = v.val 0
    linarith

theorem clusterFullCoords_affineSimplexMap {I : Type*} [Fintype I] {d : ℕ}
    (x : I → Fin d → ℝ) (u : RealSimplex I) (i : Fin (d+1)) :
    clusterFullCoords d (affineSimplexMap x u) i =
      ∑ t, u.val t * clusterFullCoords d (x t) i := by
  classical
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [clusterFullCoords, Fin.cases_zero, affineSimplexMap,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
      u.property.2, Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp [clusterFullCoords, affineSimplexMap, Finset.sum_apply]

@[simp] theorem clusterFullCoords_clusterPoints_none (d s : ℕ) (i : Fin (d+1)) :
    clusterFullCoords d (clusterPoints d s none) i = ((d+1:ℕ):ℝ)⁻¹ := by
  refine Fin.cases ?_ (fun _ => rfl) i
  simp [clusterFullCoords, clusterPoints]
  field_simp
  <;> ring

@[simp] theorem clusterFullCoords_clusterPoints_some (d s : ℕ) (c : Fin (d+1)) (j : Fin s)
    (i : Fin (d+1)) :
    clusterFullCoords d (clusterPoints d s (some (c,j))) i = if i = c then 1 else 0 := by
  classical
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun t => ?_) c <;> simp [clusterFullCoords, clusterPoints, Ne.symm (Fin.succ_ne_zero _)]
  · simp [clusterFullCoords, clusterPoints, eq_comm]

end AsymptoticSierksma
