module
public import AsymptoticSierksma.TestMapEquivariance

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

def permuteDeletedJoinFace (e : Equiv.Perm C) (s : Finset (I × C)) : Finset (I × C) := by
  classical
  exact s.image (fun ic => (ic.1,e ic.2))

@[simp]
theorem mem_permuteDeletedJoinFace (e : Equiv.Perm C) (s : Finset (I × C)) (i : I) (c : C) :
    (i,c) ∈ permuteDeletedJoinFace I C e s ↔ (i,e.symm c) ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,d⟩,hd,he⟩ := Finset.mem_image.mp h
    have hpair := Prod.mk.inj he
    rcases hpair with ⟨rfl,hc⟩
    have hd' : d = e.symm c := by simpa only [Equiv.symm_apply_apply] using congrArg e.symm hc
    simpa only [hd'] using hd
  · intro h
    exact Finset.mem_image.mpr ⟨(i,e.symm c),h,by simp⟩

theorem isDeletedJoinFace_permute (e : Equiv.Perm C) {s : Finset (I × C)}
    (hs : IsDeletedJoinFace I C s) : IsDeletedJoinFace I C (permuteDeletedJoinFace I C e s) := by
  classical
  refine ⟨Finset.image_nonempty.mpr hs.1, ?_⟩
  intro i c d hc hd
  apply e.symm.injective
  exact hs.2 i _ _ ((mem_permuteDeletedJoinFace I C e s i c).mp hc)
    ((mem_permuteDeletedJoinFace I C e s i d).mp hd)

theorem onDeletedJoinFace_permute (e : Equiv.Perm C) {s : Finset (I × C)}
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C s z) :
    OnDeletedJoinFace I C (permuteDeletedJoinFace I C e s) (permuteDeletedJoin I C e z) := by
  intro ic hic
  exact hz (ic.1,e.symm ic.2) (fun h => hic ((mem_permuteDeletedJoinFace I C e s _ _).mpr h))

theorem onDeletedJoinFace_inverse (e : Equiv.Perm C) {s : Finset (I × C)}
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C (permuteDeletedJoinFace I C e s) z) :
    OnDeletedJoinFace I C s (permuteDeletedJoin I C e.symm z) := by
  intro ic hic
  apply hz (ic.1,e ic.2)
  intro h
  exact hic (by simpa only [Equiv.symm_apply_apply] using
    (mem_permuteDeletedJoinFace I C e s ic.1 (e ic.2)).mp h)

variable (D : Type*) [Nonempty I]

theorem isZeroFreeFace_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {s : Finset (I × C)} (hs : IsZeroFreeFace I C f s) :
    IsZeroFreeFace I C f (permuteDeletedJoinFace I C e s) := by
  intro z hz hzero
  apply hs (permuteDeletedJoin I C e.symm z) (onDeletedJoinFace_inverse I C e hz)
  rw [geometricTestMap_permute, hzero]
  rfl

theorem zeroFreeComplex_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {s : Finset (I × C)} (hs : s ∈ zeroFreeComplex I C f) :
    permuteDeletedJoinFace I C e s ∈ zeroFreeComplex I C f :=
  ⟨isDeletedJoinFace_permute I C e hs.1, isZeroFreeFace_permute I C D f e hs.2⟩

theorem inZeroFreeRealization_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    {z : DeletedJoin I C} (hz : InZeroFreeRealization I C f z) :
    InZeroFreeRealization I C f (permuteDeletedJoin I C e z) := by
  obtain ⟨s,hs,hzs⟩ := hz
  exact ⟨permuteDeletedJoinFace I C e s, zeroFreeComplex_permute I C D f e hs,
    onDeletedJoinFace_permute I C e hzs⟩

/-- The actual color action restricts to the closed zero-free realization. -/
def permuteZeroFreePoint (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  ⟨permuteDeletedJoin I C e z.val, inZeroFreeRealization_permute I C D f e z.property⟩

variable [Nonempty C] [Fintype D]

/-- Equivariance of the genuine map to the finite free target, in barycentric
coordinates. This holds for every color permutation, hence for cyclic translations. -/
theorem zeroFreeTargetMap_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) (bc : Option D × C) :
    (zeroFreeTargetMap C I D f (permuteZeroFreePoint I C D f e z)).val.val bc =
      (zeroFreeTargetMap C I D f z).val.val (bc.1,e.symm bc.2) := by
  change boundaryOffset (Option D) C
      (deletedJoinTestValues I C D f (permuteDeletedJoin I C e z.val)) bc /
      boundaryTotal (Option D) C (deletedJoinTestValues I C D f (permuteDeletedJoin I C e z.val)) = _
  rw [deletedJoinTestValues_permute, boundaryOffset_colorPermutation, boundaryTotal_colorPermutation]
  rfl

end AsymptoticSierksma
