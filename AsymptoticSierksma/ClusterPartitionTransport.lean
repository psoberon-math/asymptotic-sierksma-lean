module
public import AsymptoticSierksma.ClusterTransport

/-! Explicit transport of successful partitions. The maps pull back the actual
setoid relations; no quotient is identified merely from an equality of counts. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Pulling back a successful partition along the inverse vertex-label
bijection transports the same blocks and the same point configuration. -/
theorem affine_partitions_vertexComap_mem {I J C E : Type*}
    [Fintype I] [Fintype J] [Fintype C]
    [AddCommGroup E] [Module ℝ E]
    (x : I → E) (e : I ≃ J) (i₀ : I) (c₀ : C) (P : Setoid I)
    (hP : P∈successfulColoringPartitions i₀ c₀
      (SuccessfulColoring I C (affineSimplexMap x))) :
    Setoid.comap e.symm P∈successfulColoringPartitions (e i₀) c₀
      (SuccessfulColoring J C (affineSimplexMap (x ∘ e.symm))) := by
  classical
  let : Nonempty C := ⟨c₀⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hP
  refine Finset.mem_image.mpr ⟨w ∘ e.symm,?_,?_⟩
  · simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
    exact ⟨by simpa using hw.1,(successful_affine_vertexEquiv_iff x e w).mp hw.2⟩
  · apply Setoid.ext
    intro i j
    rfl

/-- Exact change from conventional finite labels to the clustered Option
model. On relations the forward map is precomposition by `clusterLabelEquiv`,
and the inverse is precomposition by its inverse. -/
def clusterFinPartitionTransportEquiv (d s : ℕ) :
    ↥(successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring (Fin (s*(d+1)+1)) (Fin (s+1))
        (affineSimplexMap (clusterConfiguration d (s+1))))) ≃
    ↥(successfulColoringPartitions (none : Option (Fin (d+1) × Fin s))
      (none : Option (Fin s))
      (SuccessfulColoring (Option (Fin (d+1) × Fin s)) (Option (Fin s))
        (affineSimplexMap (clusterPoints d s)))) where
  toFun P := ⟨Setoid.comap (clusterLabelEquiv d s) P.val,by
    have h := affine_partitions_vertexComap_mem (clusterConfiguration d (s+1))
      (clusterLabelEquiv d s).symm 0 (0 : Fin (s+1)) P.val P.property
    have hx : clusterConfiguration d (s+1) ∘ clusterLabelEquiv d s = clusterPoints d s := by
      funext i
      change clusterPoints d s ((clusterLabelEquiv d s).symm ((clusterLabelEquiv d s) i)) = _
      rw [Equiv.symm_apply_apply]
    simp only [Equiv.symm_symm,clusterLabelEquiv_symm_zero,hx] at h
    rw [geometric_partitions_fin (affineSimplexMap (clusterPoints d s)) none
      (none : Option (Fin s)) (s+1) (by simp)]
    exact h⟩
  invFun P := ⟨Setoid.comap (clusterLabelEquiv d s).symm P.val,by
    have he := geometric_partitions_fin (affineSimplexMap (clusterPoints d s)) none
      (none : Option (Fin s)) (s+1) (by simp)
    have hP := (congrArg (fun S : Finset (Setoid (Option (Fin (d+1) × Fin s))) =>
      P.val∈S) he).mp P.property
    have h := affine_partitions_vertexComap_mem (clusterPoints d s)
      (clusterLabelEquiv d s) none (0 : Fin (s+1)) P.val hP
    have hx : clusterPoints d s ∘ (clusterLabelEquiv d s).symm =
        clusterConfiguration d (s+1) := rfl
    simpa only [clusterLabelEquiv_none,hx] using h⟩
  left_inv P := by
    apply Subtype.ext
    apply Setoid.ext
    intro i j
    change P.val.r ((clusterLabelEquiv d s) ((clusterLabelEquiv d s).symm i))
      ((clusterLabelEquiv d s) ((clusterLabelEquiv d s).symm j)) ↔ P.val.r i j
    simp
  right_inv P := by
    apply Subtype.ext
    apply Setoid.ext
    intro i j
    change P.val.r ((clusterLabelEquiv d s).symm ((clusterLabelEquiv d s) i))
      ((clusterLabelEquiv d s).symm ((clusterLabelEquiv d s) j)) ↔ P.val.r i j
    simp

/-- Formula for the actual relation after transport to the Option labels. -/
@[simp] theorem clusterFinPartitionTransportEquiv_rel (d s : ℕ)
    (P : ↥(successfulColoringPartitions (0 : Fin (s*(d+1)+1)) (0 : Fin (s+1))
      (SuccessfulColoring (Fin (s*(d+1)+1)) (Fin (s+1))
        (affineSimplexMap (clusterConfiguration d (s+1))))))
    (i j : Option (Fin (d+1) × Fin s)) :
    ((clusterFinPartitionTransportEquiv d s P).val).r i j ↔
      P.val.r (clusterLabelEquiv d s i) (clusterLabelEquiv d s j) := Iff.rfl

/-- Formula for the inverse relation on the actual conventional Fin labels. -/
@[simp] theorem clusterFinPartitionTransportEquiv_symm_rel (d s : ℕ)
    (P : ↥(successfulColoringPartitions (none : Option (Fin (d+1) × Fin s))
      (none : Option (Fin s))
      (SuccessfulColoring (Option (Fin (d+1) × Fin s)) (Option (Fin s))
        (affineSimplexMap (clusterPoints d s)))))
    (i j : Fin (s*(d+1)+1)) :
    ((clusterFinPartitionTransportEquiv d s).symm P).val.r i j ↔
      P.val.r ((clusterLabelEquiv d s).symm i) ((clusterLabelEquiv d s).symm j) := Iff.rfl

end AsymptoticSierksma
