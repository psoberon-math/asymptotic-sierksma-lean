module
public import AsymptoticSierksma.BoundaryNormalization
public import AsymptoticSierksma.PrimeTargetFree

/-! The continuous boundary-join target really has free prime cyclic action. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The positive-coordinate support of an actual target point is a target face. -/
def boundaryJoinSupport (p : ℕ) [Fact p.Prime] (B : Type*) [Fintype B]
    (z : BoundaryJoinRealization B (ZMod p)) : PrimeTargetFace p B := by
  classical
  refine ⟨Finset.univ.filter (fun bc => 0 < z.val.val bc), ?_, ?_⟩
  · by_contra h
    have hz (bc : B × ZMod p) : z.val.val bc = 0 := by
      have hn : ¬ 0 < z.val.val bc := fun hp => h ⟨bc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      exact le_antisymm (le_of_not_gt hn) (z.val.property.1 bc)
    have hs := z.val.property.2
    simp only [hz, Finset.sum_const_zero] at hs
    norm_num at hs
  · intro b
    obtain ⟨c,hc⟩ := z.property b
    exact ⟨c, by simp [hc]⟩

/-- Fixing an actual barycentric target point under color translation forces
the prime cyclic translation to be zero. No sphere/bundle identification is used. -/
theorem prime_boundary_join_point_free (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B]
    (z : BoundaryJoinRealization B (ZMod p)) (t : ZMod p)
    (h : ∀ b c, z.val.val (b,c+t) = z.val.val (b,c)) : t = 0 := by
  apply prime_target_face_free p B (boundaryJoinSupport p B z) t
  intro bc hbc
  change (bc.1,bc.2+t) ∈ Finset.univ.filter (fun bc => 0 < z.val.val bc)
  have hp : 0 < z.val.val bc := (Finset.mem_filter.mp hbc).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [h] using hp⟩

end AsymptoticSierksma
