module
public import AsymptoticSierksma.AffineDiskModelGeometry
public import AsymptoticSierksma.ZeroFreeComplex
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The actual affine image of one selected simplex. Distinct output positions
make it a deleted-join point, including every point of the simplex boundary. -/
def affineDiskSimplexImage {J I C : Type*} [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) : DeletedJoin I C :=
  ⟨⟨fun ic=>∑j,if (pos j,color j)=ic then weight.val j else 0,by
    constructor
    · intro ic
      exact Finset.sum_nonneg (fun j _=>by split <;> simp [weight.property.1])
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact weight.property.2⟩,by
    intro i c d hcd
    change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0) *
      (∑j,if (pos j,color j)=(i,d) then weight.val j else 0)=0
    by_cases hc : ∃j,(pos j,color j)=(i,c)
    · obtain ⟨j,hj⟩ := hc
      have hd : ∀j',(pos j',color j')≠(i,d) := by
        intro j' hj'
        have he : j'=j := pos.injective ((congrArg Prod.fst hj').trans (congrArg Prod.fst hj).symm)
        subst j'
        exact hcd ((congrArg Prod.snd hj).symm.trans (congrArg Prod.snd hj'))
      simp only [hd,ite_false,Finset.sum_const_zero,mul_zero]
    · have hc' : ∀j,(pos j,color j)≠(i,c) := by simpa only [not_exists] using hc
      simp only [hc',ite_false,Finset.sum_const_zero,zero_mul]⟩

/-- The selected simplex lies in its genuine prescribed original-color facet. -/
theorem affineDiskSimplexImage_in_facet {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (w : I → C) (hw : ∀j,w (pos j)=color j) :
    InColoringFacet I C w (affineDiskSimplexImage pos color weight) := by
  intro i c hic
  change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0)=0
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i hj
    exact False.elim (hic ((congrArg w (congrArg Prod.fst hj)).symm.trans
      ((hw j).trans (congrArg Prod.snd hj))))
  · rfl

/-- An omitted output position has zero weight in every color. -/
theorem affineDiskSimplexImage_unused {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) (i : I)
    (hi : i∉Set.range pos) (c : C) :
    (affineDiskSimplexImage pos color weight).val.val (i,c)=0 := by
  change (∑j,if (pos j,color j)=(i,c) then weight.val j else 0)=0
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i h
    exact False.elim (hi ⟨j,congrArg Prod.fst h⟩)
  · rfl

/-- Every lower-dimensional selected simplex maps to the actual proper skeleton. -/
theorem affineDiskSimplexImage_proper {J I C : Type*}
    [Fintype J] [Fintype I] [Fintype C]
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (hcard : Fintype.card J<Fintype.card I) :
    ∃i,∀c,(affineDiskSimplexImage pos color weight).val.val (i,c)=0 := by
  have hn : ¬Function.Surjective pos := by
    intro h
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective pos h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i,fun c=>affineDiskSimplexImage_unused pos color weight i hi c⟩

/-- Applying the actual Sarkaria section to the selected barycentric image is
exactly the barycentric sum of its selected tensor vertices. -/
theorem affineDiskSimplexImage_section {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (pos : J ↪ I) (color : J → C) (weight : RealSimplex J) :
    affineSarkariaEuclideanMap x (affineDiskSimplexImage pos color weight)=
      ∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j) := by
  unfold affineSarkariaEuclideanMap
  change (∑ic, (∑j,if (pos j,color j)=ic then weight.val j else 0) •
      affineSarkariaEuclideanVertex x ic.1 ic.2)=_
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- A zero on a selected simplex gives a genuine successful original coloring. -/
theorem affineDiskSimplexImage_zero_successful {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ) (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (w : I → C) (hw : ∀j,w (pos j)=color j)
    (hz : (∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j))=0) :
    SuccessfulColoring I C (affineSimplexMap x) w := by
  apply affineSarkariaMap_zero_successful x w (affineDiskSimplexImage pos color weight)
    (affineDiskSimplexImage_in_facet pos color weight w hw)
  apply (affineSarkariaEuclideanMap_eq_zero_iff x _).mp
  rw [affineDiskSimplexImage_section,hz]

/-- Under the actual proper-skeleton hypothesis, every selected proper simplex
is zero-free before any normalization or degree calculation. -/
theorem affineDiskSimplexImage_section_ne_zero {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D] [Nonempty I] [Nonempty C]
    (x : I → D → ℝ)
    (hzero : ∀z : DeletedJoin I C,(∃i,∀c,z.val.val (i,c)=0) →
      geometricTestMap I C D (affineSimplexMap x) z≠0)
    (pos : J ↪ I) (color : J → C) (weight : RealSimplex J)
    (hcard : Fintype.card J<Fintype.card I) :
    (∑j,weight.val j • affineSarkariaEuclideanVertex x (pos j) (color j))≠0 := by
  intro hz
  apply hzero (affineDiskSimplexImage pos color weight)
    (affineDiskSimplexImage_proper pos color weight hcard)
  rw [←affineSarkariaMap_eq_geometricTestMap]
  apply (affineSarkariaEuclideanMap_eq_zero_iff x _).mp
  rw [affineDiskSimplexImage_section,hz]

end AsymptoticSierksma
