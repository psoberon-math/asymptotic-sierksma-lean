module
public import AsymptoticSierksma.AffineDiskScores
public import AsymptoticSierksma.AffineDiskBoundary
public import AsymptoticSierksma.TestMapEquivariance
@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- The affine tensor section in its actual Euclidean target. -/
def affineSarkariaEuclideanMap {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) : EuclideanSpace ℝ (C × Option D) :=
  ∑ic : I × C,z.val.val ic • affineSarkariaEuclideanVertex x ic.1 ic.2

theorem affineSarkariaEuclideanMap_apply {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) (c : C) (j : Option D) :
    affineSarkariaEuclideanMap x z (c,j)=affineSarkariaMap x z c j := by
  change (WithLp.linearEquiv 2 ℝ ((C × Option D) → ℝ)
    (∑ic : I × C,z.val.val ic • affineSarkariaEuclideanVertex x ic.1 ic.2)) (c,j)=_
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    WithLp.coe_linearEquiv,affineSarkariaEuclideanVertex,WithLp.ofLp_toLp,affineSarkariaMap]

theorem affineSarkariaEuclideanMap_eq_zero_iff {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x z=0 ↔ affineSarkariaMap x z=0 := by
  constructor
  · intro h
    funext c j
    rw [←affineSarkariaEuclideanMap_apply,h]
    rfl
  · intro h
    ext cj
    rw [affineSarkariaEuclideanMap_apply,h]
    rfl

/-- The Euclidean tensor section is equivariant under arbitrary color
permutations, hence under the moving cyclic subgroup. -/
theorem affineSarkariaEuclideanMap_permute {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) (j : Option D) :
    affineSarkariaEuclideanMap x (permuteDeletedJoin I C e z) (c,j)=
      affineSarkariaEuclideanMap x z (e.symm c,j) := by
  simp only [affineSarkariaEuclideanMap_apply,affineSarkariaMap_eq_geometricTestMap,
    geometricTestMap_permute]

theorem affineSarkariaEuclideanVertex_mem_reduced {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (c : C) :
    affineSarkariaEuclideanVertex x i c ∈ affineEuclideanReducedSpace C (Option D) := by
  have hcard : (Fintype.card C : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=C)
  intro j
  change ∑c',affineSarkariaVertex x i c c' j=0
  simp only [affineSarkariaVertex,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hcard]

theorem affineSarkariaEuclideanMap_mem_reduced {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaEuclideanMap x z ∈ affineEuclideanReducedSpace C (Option D) := by
  apply Submodule.sum_mem
  intro ic _
  exact Submodule.smul_mem _ _ (affineSarkariaEuclideanVertex_mem_reduced x ic.1 ic.2)

/-- The selected boundary section satisfies the geometric separation estimate
for every independent shift, using actual scores rather than a score premise. -/
theorem affineDisk_selected_boundary_estimate {I C F D J : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (s : Finset J) (pos : J → I)
    (v : J → affineEuclideanFixedSpace C F (Option D)) (a : J → C) (t : I → C)
    (weight : J → ℝ) (y : EuclideanSpace ℝ ((C ⊕ F) × Option D)) (M ε : ℝ)
    (hweight : ∀j∈s,0≤weight j) (hsum : ∑j∈s,weight j=1)
    (hM : ∀j∈s,∀c : C ⊕ F,‖affineSarkariaEuclideanVertex x (pos j) c‖≤M)
    (hmesh : ∀j∈s,‖y-(v j).val‖≤ε) :
    ⟪∑j∈s,weight j • affineSarkariaEuclideanVertex x (pos j)
      (affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j))),y⟫_ℝ≤M*ε := by
  exact affineDisk_boundary_section_estimate s
    (fun j => affineSarkariaEuclideanVertex x (pos j)
      (affineDiskBoundaryColor x (pos j) (v j) (a j+t (pos j))))
    (fun j => (v j).val) weight y M ε hweight hsum
    (fun j hj => hM j hj _) hmesh
    (fun j _ => affineDiskBoundaryColor_nonpos x (pos j) (v j) (a j+t (pos j)))

end AsymptoticSierksma
