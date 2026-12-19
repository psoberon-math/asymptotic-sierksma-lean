module
public import AsymptoticSierksma.PartitionRelabel
public import AsymptoticSierksma.SelectionAffineHulls
public import AsymptoticSierksma.UnfinishedTargets
public import AsymptoticSierksma.ClusterModel

/-! Transport of the literal original-label partition count under bijections
of vertex labels and color names. Coincident point images remain separate labels. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Reindexing a point configuration and its coloring preserves every actual
color-class convex hull, hence the common-point success condition. -/
theorem successful_affine_vertexEquiv_iff {I J C E : Type*}
    [Fintype I] [Fintype J] [Fintype C] [Nonempty C]
    [AddCommGroup E] [Module ℝ E]
    (x : I → E) (e : I ≃ J) (w : I → C) :
    SuccessfulColoring I C (affineSimplexMap x) w ↔
      SuccessfulColoring J C (affineSimplexMap (x ∘ e.symm)) (w ∘ e.symm) := by
  have hh (c : C) : (x ∘ e.symm) '' {j | (w ∘ e.symm) j=c} = x '' {i | w i=c} := by
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e.symm j,hj,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e i,by simpa using hi,by simp⟩
  simp only [successful_affine_iff_common_hulls,hh]

/-- A root-preserving bijection of original vertex labels preserves the
number of successful unordered partitions. Rooted colorings are transported
bijectively before cancelling their exact common factorial multiplicity. -/
theorem affine_partition_count_vertexEquiv {I J C E : Type*}
    [Fintype I] [Fintype J] [Fintype C]
    [AddCommGroup E] [Module ℝ E]
    (x : I → E) (e : I ≃ J) (i₀ : I) (c₀ : C) :
    (successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C (affineSimplexMap x))).card =
      (successfulColoringPartitions (e i₀) c₀
        (SuccessfulColoring J C (affineSimplexMap (x ∘ e.symm)))).card := by
  classical
  let : Nonempty I := ⟨i₀⟩
  let : Nonempty J := ⟨e i₀⟩
  let : Nonempty C := ⟨c₀⟩
  have hraw :
      (rootedSuccessfulColorings i₀ c₀ (SuccessfulColoring I C (affineSimplexMap x))).card =
      (rootedSuccessfulColorings (e i₀) c₀
        (SuccessfulColoring J C (affineSimplexMap (x ∘ e.symm)))).card := by
    apply Finset.card_bij (fun w _ => w ∘ e.symm)
    · intro w hw
      simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
      exact ⟨by simpa using hw.1,(successful_affine_vertexEquiv_iff x e w).mp hw.2⟩
    · intro w hw z hz h
      funext i
      simpa using congrFun h (e i)
    · intro w hw
      simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hw
      refine ⟨w ∘ e,?_,?_⟩
      · simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨hw.1,(successful_affine_vertexEquiv_iff x e (w ∘ e)).mpr ?_⟩
        simpa only [Function.comp_def,e.apply_symm_apply] using hw.2
      · funext j
        simp
  rw [geometric_rootedColorings_card I C (affineSimplexMap x) i₀ c₀,
    geometric_rootedColorings_card J C (affineSimplexMap (x ∘ e.symm)) (e i₀) c₀] at hraw
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hraw

/-- The conventional `Fin` endpoint counts exactly the unordered successful
partitions of the Option model, retaining the barycenter and every corner copy
as distinct original labels. The distinguished roots correspond to `none`. -/
theorem clusterConfiguration_partition_count (d s : ℕ) :
    tverbergPartitionCount (s*(d+1)) (s+1)
      (affineSimplexMap (clusterConfiguration d (s+1))) =
    (successfulColoringPartitions (none : Option (Fin (d+1) × Fin s))
      (none : Option (Fin s))
      (SuccessfulColoring (Option (Fin (d+1) × Fin s)) (Option (Fin s))
        (affineSimplexMap (clusterPoints d s)))).card := by
  have h := affine_partition_count_vertexEquiv (clusterPoints d s) (clusterLabelEquiv d s)
    none (0 : Fin (s+1))
  calc
    _ = (successfulColoringPartitions (none : Option (Fin (d+1) × Fin s))
        (0 : Fin (s+1))
        (SuccessfulColoring (Option (Fin (d+1) × Fin s)) (Fin (s+1))
          (affineSimplexMap (clusterPoints d s)))).card := by
      have he : clusterConfiguration d (s+1) = clusterPoints d s ∘ (clusterLabelEquiv d s).symm := rfl
      rw [he]
      simpa only [clusterLabelEquiv_none,tverbergPartitionCount] using h.symm
    _ = _ := congrArg Finset.card (geometric_partitions_fin
      (affineSimplexMap (clusterPoints d s)) none (none : Option (Fin s)) (s+1)
      (by simp)).symm

end AsymptoticSierksma
