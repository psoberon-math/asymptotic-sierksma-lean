module
public import AsymptoticSierksma.RefinementGeometry

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nontrivial C]

/-- Every original vertex belongs to the closed zero-free subcomplex whenever
there is more than one color. -/
theorem singleton_mem_zeroFreeComplex (f : RealSimplex I → D → ℝ) (v : I × C) :
    {v} ∈ zeroFreeComplex I C f := by
  classical
  refine ⟨(deletedJoinComplex I C).singleton_mem v, ?_⟩
  intro z hz hzero
  obtain ⟨c,hc⟩ := exists_ne v.2
  have hm : colorMass I C z c = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hz (i,c) (by simp only [Finset.mem_singleton]; intro h; exact hc (congrArg Prod.snd h))
  have hw := (geometricTestMap_zero_iff I C D f z).mp hzero |>.1 c
  rw [hm] at hw
  exact (one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := C))) hw.symm

/-- Actual original vertices, as points of the deleted join. -/
def originalJoinVertex (v : I × C) : DeletedJoin I C := by
  classical
  exact simplexOnDeletedJoinFace I C
    ⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩ {v}
    ((deletedJoinComplex I C).singleton_mem v)
    (fun ic hic => by simp only [Finset.mem_singleton] at hic; exact Pi.single_eq_of_ne hic 1)

/-- The same vertices in the compact zero-free realization. -/
def originalZeroFreeVertex (f : RealSimplex I → D → ℝ) (v : I × C) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} := by
  classical
  refine ⟨originalJoinVertex I C v, {v}, singleton_mem_zeroFreeComplex I C D f v, ?_⟩
  intro ic hic
  simp only [Finset.mem_singleton] at hic
  exact Pi.single_eq_of_ne hic 1

theorem originalZeroFreeVertex_onFace (f : RealSimplex I → D → ℝ)
    (s : Finset (I × C)) (v : I × C) (hv : v ∈ s) :
    OnDeletedJoinFace I C s (originalZeroFreeVertex I C D f v).val := by
  classical
  intro ic hic
  change (Pi.single v (1 : ℝ) : I × C → ℝ) ic = 0
  have hne : ic ≠ v := fun he => hic (he.symm ▸ hv)
  simp only [Pi.single_apply, if_neg hne]

/-- Original deleted-join faces have at most one vertex per original label. -/
theorem deletedJoinFace_card_le (s : Finset (I × C)) (hs : IsDeletedJoinFace I C s) :
    s.card ≤ Fintype.card I := by
  classical
  have hi : Set.InjOn Prod.fst (s : Set (I × C)) := by
    intro x hx y hy hxy
    rcases x with ⟨i,c⟩
    rcases y with ⟨j,d⟩
    change i = j at hxy
    subst j
    exact Prod.ext rfl (hs.2 i c d hx hy)
  have h := Finset.card_le_card (Finset.subset_univ (s.image Prod.fst))
  rw [Finset.card_image_of_injOn hi, Finset.card_univ] at h
  exact h

/-- The ordinary real simplex has diameter at most one in the coordinate
sup metric, hence supplies the initial mesh estimate. -/
theorem realSimplex_dist_le_one {A : Type*} [Fintype A] (x y : RealSimplex A) :
    dist x y ≤ 1 := by
  change dist x.val y.val ≤ 1
  rw [dist_pi_le_iff zero_le_one]
  intro a
  have hx := mem_Icc_of_mem_stdSimplex x.property a
  have hy := mem_Icc_of_mem_stdSimplex y.property a
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem zeroFreeRealization_dist_le_one (f : RealSimplex I → D → ℝ)
    (x y : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) : dist x y ≤ 1 :=
  realSimplex_dist_le_one x.val.val y.val.val

end AsymptoticSierksma
