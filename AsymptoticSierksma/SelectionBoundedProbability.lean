module
public import AsymptoticSierksma.SelectionPaddingProbability
public import AsymptoticSierksma.SelectionAffineHulls
public import AsymptoticSierksma.SelectionHellyCoordinates

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set
attribute [local instance] Classical.propDecidable

/-- Transport iid sampling between flat arrays of slots and independent blocks. -/
theorem selection_flat_probability {I : Type*} [Fintype I] (p d : ℕ) (x : I → Fin d → ℝ) :
    uniformCountingProbability (iidHullMeeting (r:=p) (s:=d+1) x) =
    uniformCountingProbability (fun w : Fin p → Fin (d+1) → I =>
      (⋂ i, iidBlockHull (d+1) x (w i)).Nonempty) := by
  classical
  let e := Equiv.curry (Fin p) (Fin (d+1)) I
  have h (w : Fin p × Fin (d+1) → I) :
      iidHullMeeting x w ↔ (⋂ i, iidBlockHull (d+1) x (e w i)).Nonempty := by
    simp only [iidHullMeeting,Set.Nonempty,Set.mem_iInter,iidBlockHull,e,Equiv.curry_apply,Function.curry_apply]
  unfold uniformCountingProbability
  let ec := e.subtypeEquiv (q := fun w : Fin p → Fin (d+1) → I => (⋂ i, iidBlockHull (d+1) x (w i)).Nonempty) h
  rw [Fintype.card_congr e, Fintype.card_congr ec]

/-- Finite lower bound after padding exactly d additional slots.
Here the geometric bounded-block theorem is exposed as a separate premise. -/
theorem selection_probability_of_bounded {I : Type*} [Fintype I] [Nonempty I]
    (p d : ℕ) [Fact p.Prime] (x : I → Fin d → ℝ)
    (hb : ∀ y : Fin ((p-1)*(d+1)+1) → Fin d → ℝ,
      p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*
        boundedTverbergPartitionCount ((p-1)*(d+1)) p (d+1) y) :
    ∃ L : ℕ, p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1))*(p-1).factorial*L ∧
      (L:ℚ)*((p.factorial:ℚ)*((d+1).factorial:ℚ)^p)/((p*(d+1)).factorial:ℚ) ≤
        uniformCountingProbability (fun w : Fin p → Fin (d+1) → I =>
          (⋂ i, iidBlockHull (d+1) x (w i)).Nonempty) := by
  classical
  let n := (p-1)*(d+1)
  let count := fun y : Fin (n+1) → Fin d → ℝ => boundedTverbergPartitionCount n p (d+1) y
  have hex : ∃ l : ℕ, ∃ y, count y = l := ⟨_,0,rfl⟩
  obtain ⟨y,hy⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,?_,?_⟩
  · simpa only [← hy] using hb y
  rw [← selection_flat_probability]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : Fintype.card (Fin (n+1) ⊕ Fin d) = Fintype.card (Fin p × Fin (d+1)) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,n]
    rw [show p*(d+1) = (p-1+1)*(d+1) from by rw [Nat.sub_add_cancel hp]]
    ring
  let b := Fintype.equivOfCardEq hn
  apply padding_exchangeable_probability_lower p (d+1) _ (by omega) b x
  intro w
  let z := fun i : Fin (n+1) => x (w (b (.inl i)))
  let good := fun c : Fin (n+1) → Fin p =>
    SuccessfulColoring _ _ (affineSimplexMap z) c ∧ ColoringBlocksBounded (d+1) c
  refine ⟨successfulColoringPartitions 0 0 good,Nat.find_min' hex ⟨z,rfl⟩,?_⟩
  intro q hq
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hq
  change c ∈ rootedSuccessfulColorings _ _ good at hc
  simp only [rootedSuccessfulColorings, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨_,hgeom,hsize⟩ := hc
  refine ⟨c,he,?_,(successful_affine_iff_common_hulls z c).1 hgeom⟩
  intro a
  rw [Fintype.card_subtype]
  convert hsize a using 1
  congr 1
  ext i
  simp
end AsymptoticSierksma
