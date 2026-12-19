module
public import AsymptoticSierksma.ClusterChart
public import Mathlib.Data.Fintype.Card
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Full barycentric mass of one corner in a simplex point on the clustered labels. -/
def clusterCornerMass (d s : ℕ) (u : RealSimplex (Option (Fin (d+1)×Fin s)))
    (i : Fin (d+1)) : ℝ :=
  u.val none*((d+1:ℕ):ℝ)⁻¹+∑j:Fin s,u.val (some (i,j))

theorem clusterCornerMass_sum (d s : ℕ) (u : RealSimplex (Option (Fin (d+1)×Fin s))) :
    ∑i,clusterCornerMass d s u i=1 := by
  have hu := u.property.2
  simp only [Fintype.sum_option,Fintype.sum_prod_type] at hu
  simp only [clusterCornerMass,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd : ((d+1:ℕ):ℝ)≠0 := by positivity
  have he : ((d+1:ℕ):ℝ)*(u.val none*((d+1:ℕ):ℝ)⁻¹)=u.val none := by field_simp
  rw [he]
  exact hu

/-- Covering all colors except a distinguished one with exactly the available
number of labels forces bijectivity onto those other colors. -/
theorem cluster_colors_injective_of_other_surjective (s : ℕ)
    (f : Fin s→Option (Fin s)) (c₀ : Option (Fin s))
    (hf : ∀c,c≠c₀→∃j,f j=c) : Function.Injective f ∧ ∀j,f j≠c₀ := by
  classical
  have havoid : ∀j,f j≠c₀ := by
    intro j hj
    have hs : Function.Surjective f := by
      intro c
      by_cases hc:c=c₀
      · exact ⟨j,hj.trans hc.symm⟩
      · exact hf c hc
    have hcard := Fintype.card_le_of_surjective f hs
    simp at hcard
  let g : Fin s→{c:Option (Fin s)//c≠c₀} := fun j=>⟨f j,havoid j⟩
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨j,hj⟩ := hf c.val c.property
    exact ⟨j,Subtype.ext hj⟩
  have hcard : Fintype.card (Fin s)=Fintype.card {c:Option (Fin s)//c≠c₀} := by
    rw [Fintype.card_subtype_compl (fun c:Option (Fin s)=>c=c₀)]
    simp
  have hinj := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg,hcard⟩).1
  exact ⟨fun j k h=>hinj (Subtype.ext h),havoid⟩

/-- Equal full barycentric coordinates force the exact cluster pattern.
The simplex weights are genuine nonnegative normalized coefficients; no
strict-interior or nondegeneracy assumption is made. -/
theorem clusterPattern_of_cornerMass (d s : ℕ)
    (w : Option (Fin (d+1)×Fin s)→Option (Fin s))
    (u : Option (Fin s)→RealSimplex (Option (Fin (d+1)×Fin s)))
    (hsupport : ∀c l,w l≠c→(u c).val l=0)
    (hequal : ∀c c' i,clusterCornerMass d s (u c) i=clusterCornerMass d s (u c') i) :
    ClusterPattern w := by
  classical
  let c₀ := w none
  have hmiss (i : Fin (d+1)) : ∃c,∀j,w (some (i,j))≠c := by
    have hn : ¬Function.Surjective (fun j:Fin s=>w (some (i,j))) := by
      intro h
      have hc := Fintype.card_le_of_surjective _ h
      simp at hc
    obtain ⟨c,hc⟩ := not_forall.mp hn
    exact ⟨c,fun j hj=>hc ⟨j,hj⟩⟩
  have hcenter : 0<(u c₀).val none := by
    have hnonneg := (u c₀).property.1 none
    by_contra! hn
    have hz : (u c₀).val none=0 := le_antisymm hn hnonneg
    have hnone (c : Option (Fin s)) : (u c).val none=0 := by
      by_cases hc:c=c₀
      · simpa [hc] using hz
      · exact hsupport c none (Ne.symm hc)
    have hzero (i : Fin (d+1)) : clusterCornerMass d s (u c₀) i=0 := by
      obtain ⟨c,hc⟩ := hmiss i
      rw [hequal c₀ c i]
      simp [clusterCornerMass,hnone,fun j=>hsupport c (some (i,j)) (hc j)]
    have hsum := clusterCornerMass_sum d s (u c₀)
    simp only [hzero,Finset.sum_const_zero] at hsum
    norm_num at hsum
  intro i
  apply cluster_colors_injective_of_other_surjective s _ c₀
  intro c hc
  by_contra hn
  have hci : ∀j,w (some (i,j))≠c := fun j hj=>hn ⟨j,hj⟩
  have hz : clusterCornerMass d s (u c) i=0 := by
    simp [clusterCornerMass,hsupport c none (Ne.symm hc),fun j=>hsupport c (some (i,j)) (hci j)]
  have hp : 0<clusterCornerMass d s (u c₀) i := by
    apply add_pos_of_pos_of_nonneg (mul_pos hcenter (by positivity))
    exact Finset.sum_nonneg (fun j _=>(u c₀).property.1 (some (i,j)))
  rw [hequal c₀ c i,hz] at hp
  exact lt_irrefl _ hp

/-- Restoring the dropped coordinate of the actual affine image gives
exactly the full corner-mass formula, including the barycenter label. -/
theorem clusterFullCoords_eq_cornerMass (d s : ℕ)
    (u : RealSimplex (Option (Fin (d+1)×Fin s))) (i : Fin (d+1)) :
    clusterFullCoords d (affineSimplexMap (clusterPoints d s) u) i=clusterCornerMass d s u i := by
  rw [clusterFullCoords_affineSimplexMap]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,
    clusterFullCoords_clusterPoints_none,clusterFullCoords_clusterPoints_some,
    mul_ite,mul_one,mul_zero]
  simp [clusterCornerMass]

/-- Actual success for the standard clustered simplex forces every ordinary
cluster to use each color other than the center's color exactly once.
This holds also in dimension zero and when there are no ordinary copies. -/
theorem clusterPattern_of_success (d s : ℕ)
    (w : Option (Fin (d+1)×Fin s)→Option (Fin s))
    (h : SuccessfulColoring _ _ (affineSimplexMap (clusterPoints d s)) w) :
    ClusterPattern w := by
  obtain ⟨u,hsupport,hequal⟩ := h
  apply clusterPattern_of_cornerMass d s w u hsupport
  intro c c' i
  rw [←clusterFullCoords_eq_cornerMass,←clusterFullCoords_eq_cornerMass,hequal c c']

end AsymptoticSierksma
