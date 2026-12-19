module
public import AsymptoticSierksma.DiscreteVertexStars
public import AsymptoticSierksma.ZeroFreeEquivariance
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# The genuine translation action on the deleted join

The group is written multiplicatively only to use Lean's action interface.
Its action on colors is ordinary addition, and its action on barycentric
coordinates is inverse translation. All point actions and star transport
are proved from the actual test map.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (I C : Type*) [AddCommGroup C]

/-- Ordinary addition by a color, as a permutation. -/
def colorTranslationPerm (t : C) : Equiv.Perm C where
  toFun c := t+c
  invFun c := -t+c
  left_inv c := by simp [add_assoc]
  right_inv c := by simp [add_assoc]

/-- The actual regular translation action on colored original labels. -/
instance colorVertexAction : MulAction (Multiplicative C) (I × C) where
  smul g v := (v.1,g.toAdd+v.2)
  one_smul v := by
    change (v.1, (0:C)+v.2) = v
    simp
  mul_smul g h v := by
    change (v.1,(g.toAdd+h.toAdd)+v.2) = (v.1,g.toAdd+(h.toAdd+v.2))
    simp [add_assoc]

@[simp]
theorem colorVertex_smul (g : Multiplicative C) (v : I × C) :
    g • v = (v.1,g.toAdd+v.2) := rfl

/-- The corresponding linear coordinate-permutation action. -/
instance colorCoordinateAction : DistribMulAction (Multiplicative C) ((I × C) → ℝ) where
  smul g x v := x (v.1,-g.toAdd+v.2)
  one_smul x := by
    funext v
    change x (v.1,-(0:C)+v.2) = x v
    simp
  mul_smul g h x := by
    funext v
    change x (v.1,-(g.toAdd+h.toAdd)+v.2) = x (v.1,-h.toAdd+(-g.toAdd+v.2))
    simp [add_assoc, add_left_comm, add_comm]
  smul_zero g := rfl
  smul_add g x y := rfl

instance colorCoordinate_smulComm :
    SMulCommClass (Multiplicative C) ℝ ((I × C) → ℝ) where
  smul_comm g r x := rfl

@[simp]
theorem colorCoordinate_smul (g : Multiplicative C) (x : (I × C) → ℝ) (v : I × C) :
    (g • x) v = x (v.1,-g.toAdd+v.2) := rfl

variable [Fintype I] [Fintype C]
local instance : DecidableEq (I × C) := Classical.decEq _

instance deletedJoinTranslationAction : MulAction (Multiplicative C) (DeletedJoin I C) where
  smul g z := permuteDeletedJoin I C (colorTranslationPerm C g.toAdd) z
  one_smul z := by
    apply Subtype.ext; apply Subtype.ext; funext v
    change z.val.val (v.1,-(0:C)+v.2) = z.val.val v
    simp
  mul_smul g h z := by
    apply Subtype.ext; apply Subtype.ext; funext v
    change z.val.val (v.1,-(g.toAdd+h.toAdd)+v.2) =
      z.val.val (v.1,-h.toAdd+(-g.toAdd+v.2))
    simp [add_assoc, add_left_comm, add_comm]

@[simp]
theorem deletedJoin_smul_coordinates (g : Multiplicative C) (z : DeletedJoin I C) :
    (g • z).val.val = g • z.val.val := rfl

/-- The regular color action is free on every point of the actual deleted join. -/
theorem deletedJoin_translation_free (g : Multiplicative C) (z : DeletedJoin I C)
    (h : g • z = z) : g = 1 := by
  have hne : ∃ v, z.val.val v ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hz := z.val.property.2
    simp only [hn, Finset.sum_const_zero] at hz
    norm_num at hz
  obtain ⟨⟨i,c⟩,hc⟩ := hne
  have he : z.val.val (i,-g.toAdd+c) = z.val.val (i,c) :=
    congrArg (fun w : DeletedJoin I C => w.val.val (i,c)) h
  have hcolor : -g.toAdd+c = c := by
    by_contra hcolor
    have hz := z.property i (-g.toAdd+c) c hcolor
    rw [he] at hz
    exact hc (mul_self_eq_zero.mp hz)
  have hg : g.toAdd = 0 := by
    have hn := add_right_cancel (show -g.toAdd+c = 0+c by simpa using hcolor)
    simpa using congrArg Neg.neg hn
  exact Multiplicative.toAdd.injective hg

variable (D : Type*) [Nonempty I]

instance zeroFreeTranslationAction (f : RealSimplex I → D → ℝ) :
    MulAction (Multiplicative C)
      {z : DeletedJoin I C // InZeroFreeRealization I C f z} where
  smul g z := permuteZeroFreePoint I C D f (colorTranslationPerm C g.toAdd) z
  one_smul z := Subtype.ext (one_smul (Multiplicative C) z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

@[simp]
theorem zeroFree_smul_coordinates (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z}) :
    (g • z).val.val.val = g • z.val.val.val := rfl

theorem zeroFree_translation_free (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (h : g • z = z) : g = 1 :=
  deletedJoin_translation_free I C g z.val (congrArg Subtype.val h)

/-- Translation preserves the actual zero-free face complex. -/
theorem zeroFreeComplex_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) {s : Finset (I × C)} (hs : s ∈ zeroFreeComplex I C f) :
    g • s ∈ zeroFreeComplex I C f := by
  classical
  have he : g • s = permuteDeletedJoinFace I C (colorTranslationPerm C g.toAdd) s := by
    ext v
    simp only [Finset.mem_smul_finset, permuteDeletedJoinFace, Finset.mem_image]
    rfl
  rw [he]
  exact zeroFreeComplex_permute I C D f (colorTranslationPerm C g.toAdd) hs

variable [Fintype D]

/-- The actual normalized test map transports positive target-coordinate stars. -/
theorem zeroFreeVertexStar_smul (f : RealSimplex I → D → ℝ)
    (g : Multiplicative C) (w : Option D × C)
    (z : {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (hz : z ∈ zeroFreeVertexStar C I D f w) :
    g • z ∈ zeroFreeVertexStar C I D f (g • w) := by
  change 0 < (zeroFreeTargetMap C I D f
    (permuteZeroFreePoint I C D f (colorTranslationPerm C g.toAdd) z)).val.val
      (w.1,g.toAdd+w.2)
  rw [zeroFreeTargetMap_permute]
  change 0 < (zeroFreeTargetMap C I D f z).val.val w at hz
  simpa [colorTranslationPerm, add_assoc] using hz

end AsymptoticSierksma
