module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import AsymptoticSierksma.TestMapZeros
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- The actual augmented affine vertex `(x_i,1)`. -/
def affineAugmentedVertex {I D : Type*} (x : I → D → ℝ) (i : I) : Option D → ℝ
  | none => 1
  | some j => x i j

/-- Sarkaria's affine tensor vertex in ordinary coordinates:
`(x_i,1) ⊗ (e_c − 1/card C)`. -/
def affineSarkariaVertex {I C D : Type*} [Fintype C]
    (x : I → D → ℝ) (i : I) (c : C) : C → Option D → ℝ :=
  fun c' j => affineAugmentedVertex x i j * ((if c'=c then 1 else 0) - 1/(Fintype.card C : ℝ))

/-- Affine extension of the actual tensor vertices to join barycentric coordinates. -/
def affineSarkariaMap {I C D : Type*} [Fintype I] [Fintype C]
    (x : I → D → ℝ) (z : DeletedJoin I C) : C → Option D → ℝ :=
  ∑ ic : I × C,z.val.val ic • affineSarkariaVertex x ic.1 ic.2

/-- The affine tensor formula is exactly the continuous test map already used
for successful original-label faces, including vanishing color weights. -/
theorem affineSarkariaMap_eq_geometricTestMap {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (z : DeletedJoin I C) :
    affineSarkariaMap x z=geometricTestMap I C D (affineSimplexMap x) z := by
  have hv : deletedJoinTestValues I C D (affineSimplexMap x) z =
      fun c j => ∑i,z.val.val (i,c)*affineAugmentedVertex x i j := by
    funext c j
    cases j with
    | none => simp [deletedJoinTestValues,parameterTestValues,deletedJoinToParameters,
        augmentedValue,affineAugmentedVertex,colorMass]
    | some j =>
      change colorMass I C z c * (affineSimplexMap x (colorPoint I C z c)) j = _
      simp only [affineSimplexMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        affineAugmentedVertex,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_assoc,colorMass_mul_colorPoint]
  funext c j
  simp only [affineSarkariaMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    affineSarkariaVertex,geometricTestMap,hv,centerValues]
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,mul_assoc,Finset.sum_sub_distrib]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  simp only [div_eq_mul_inv,one_mul,←mul_assoc,←Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- Every zero gives a successful partition in its actual closed face. -/
theorem affineSarkariaMap_zero_successful {I C D : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (w : I → C) (z : DeletedJoin I C)
    (hz : InColoringFacet I C w z) (hzero : affineSarkariaMap x z=0) :
    SuccessfulColoring I C (affineSimplexMap x) w := by
  rw [affineSarkariaMap_eq_geometricTestMap] at hzero
  exact successfulColoring_of_facet_zero I C D _ w z hz hzero

/-- Scores sum to zero over all colors at each original vertex. -/
theorem affineSarkariaVertex_sum_colors {I C D : Type*} [Fintype C] [Nonempty C]
    (x : I → D → ℝ) (i : I) : (∑c: C,affineSarkariaVertex x i c)=0 := by
  have hcard : (Fintype.card C : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=C)
  funext c' j
  simp only [Finset.sum_apply,affineSarkariaVertex,Pi.zero_apply]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [hcard]

/-- Relabeling the color index acts on the actual tensor vertex. -/
theorem affineSarkariaVertex_relabel {I C D : Type*} [Fintype C]
    (x : I → D → ℝ) (i : I) (e : Equiv.Perm C) (c c' : C) (j : Option D) :
    affineSarkariaVertex x i (e c) (e c') j=affineSarkariaVertex x i c c' j := by
  simp [affineSarkariaVertex]

/-- The same tensor coordinates in their genuine Euclidean inner-product space. -/
def affineSarkariaEuclideanVertex {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (c : C) : EuclideanSpace ℝ (C × Option D) :=
  WithLp.toLp 2 (fun cj => affineSarkariaVertex x i c cj.1 cj.2)

/-- The orbitwise score is the actual Euclidean scalar product. -/
def affineSarkariaScore {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) (c : C) : ℝ :=
  ⟪affineSarkariaEuclideanVertex x i c,v⟫_ℝ

theorem affineSarkariaScore_sum {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) :
    (∑c,affineSarkariaScore x i v c)=0 := by
  unfold affineSarkariaScore
  rw [←sum_inner]
  have hz : (∑c : C,affineSarkariaEuclideanVertex x i c)=0 := by
    ext cj
    change (WithLp.linearEquiv 2 ℝ ((C × Option D) → ℝ)
      (∑c : C,affineSarkariaEuclideanVertex x i c)) cj=0
    rw [map_sum]
    simpa only [Finset.sum_apply,Pi.zero_apply,affineSarkariaEuclideanVertex,
      WithLp.coe_linearEquiv,WithLp.ofLp_toLp] using
      congrFun (congrFun (affineSarkariaVertex_sum_colors x i) cj.1) cj.2
  rw [hz,inner_zero_left]

end AsymptoticSierksma
