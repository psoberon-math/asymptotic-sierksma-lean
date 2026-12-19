module
public import AsymptoticSierksma.BoundaryNormalization

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

/-- The genuine action of a color permutation on barycentric deleted-join points. -/
def permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) : DeletedJoin I C :=
  ⟨⟨fun ic => z.val.val (ic.1,e.symm ic.2), by
    constructor
    · intro ic; exact z.val.property.1 _
    · rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i : I, ∑ c : C, z.val.val (i,c) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact e.symm.sum_comp (fun c => z.val.val (i,c))
        _ = 1 := by rw [← Fintype.sum_prod_type]; exact z.val.property.2⟩, by
    intro i c d hcd
    exact z.property i (e.symm c) (e.symm d) (fun h => hcd (e.symm.injective h))⟩

@[simp]
theorem permuteDeletedJoin_symm (e : Equiv.Perm C) (z : DeletedJoin I C) :
    permuteDeletedJoin I C e.symm (permuteDeletedJoin I C e z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext ic
  simp [permuteDeletedJoin]

@[fun_prop]
theorem continuous_permuteDeletedJoin (e : Equiv.Perm C) :
    Continuous (permuteDeletedJoin I C e) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ic
  exact (continuous_simplex_coordinate (I × C) (ic.1,e.symm ic.2)).comp continuous_subtype_val

@[simp]
theorem colorMass_permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) :
    colorMass I C (permuteDeletedJoin I C e z) c = colorMass I C z (e.symm c) := rfl

variable [Nonempty I]

@[simp]
theorem colorPoint_permuteDeletedJoin (e : Equiv.Perm C) (z : DeletedJoin I C) (c : C) :
    colorPoint I C (permuteDeletedJoin I C e z) c = colorPoint I C z (e.symm c) := by
  by_cases hc : colorMass I C z (e.symm c) = 0
  · simp [colorPoint, colorMass_permuteDeletedJoin, hc]
  · apply Subtype.ext
    funext i
    apply mul_left_cancel₀ hc
    have h := colorMass_mul_colorPoint I C (permuteDeletedJoin I C e z) c i
    rw [colorMass_permuteDeletedJoin] at h
    exact h.trans (colorMass_mul_colorPoint I C z (e.symm c) i).symm

variable (D : Type*)

/-- Weighted values are natural under arbitrary color permutations. -/
theorem deletedJoinTestValues_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : DeletedJoin I C) :
    deletedJoinTestValues I C D f (permuteDeletedJoin I C e z) =
      fun c => deletedJoinTestValues I C D f z (e.symm c) := by
  funext c j
  change colorMass I C (permuteDeletedJoin I C e z) c *
      augmentedValue I D f (colorPoint I C (permuteDeletedJoin I C e z) c) j = _
  rw [colorMass_permuteDeletedJoin, colorPoint_permuteDeletedJoin]
  rfl

/-- The actual geometric test map is equivariant, before any approximation. -/
theorem geometricTestMap_permute (f : RealSimplex I → D → ℝ) (e : Equiv.Perm C)
    (z : DeletedJoin I C) :
    geometricTestMap I C D f (permuteDeletedJoin I C e z) =
      fun c => geometricTestMap I C D f z (e.symm c) := by
  rw [geometricTestMap, deletedJoinTestValues_permute]
  funext c j
  simp only [centerValues, geometricTestMap]
  rw [e.symm.sum_comp (fun c => deletedJoinTestValues I C D f z c j)]

end AsymptoticSierksma
