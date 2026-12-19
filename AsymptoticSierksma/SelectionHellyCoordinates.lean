module
public import AsymptoticSierksma.SelectionHellyHull
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Changing real coordinates by a linear equivalence preserves the sampled
convex hull, including repeated labels. -/
theorem iidBlockHull_linearEquiv {I E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E≃ₗ[ℝ]F) (s : ℕ) (x:I→E) (b:Fin s→I) (z:E) :
    e z∈iidBlockHull s (fun i=>e (x i)) b ↔ z∈iidBlockHull s x b := by
  have he : e '' iidBlockHull s x b=iidBlockHull s (fun i=>e (x i)) b := by
    unfold iidBlockHull
    change e.toLinearMap '' convexHull ℝ (Set.range (fun j=>x (b j)))=_
    rw [e.toLinearMap.image_convexHull,←Set.range_comp]
    rfl
  rw [←he]
  constructor
  · rintro ⟨y,hy,h⟩
    exact e.injective h ▸ hy
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem iidBlockHull_intersection_linearEquiv {I E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E≃ₗ[ℝ]F) (s r : ℕ) (x:I→E) (w:Fin r→Fin s→I) :
    (⋂i,iidBlockHull s (fun j=>e (x j)) (w i)).Nonempty ↔
      (⋂i,iidBlockHull s x (w i)).Nonempty := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨e.symm z,Set.mem_iInter.mpr fun i=>?_⟩
    apply (iidBlockHull_linearEquiv e s x (w i) (e.symm z)).mp
    simpa only [e.apply_symm_apply] using Set.mem_iInter.mp hz i
  · rintro ⟨z,hz⟩
    exact ⟨e z,Set.mem_iInter.mpr fun i=>(iidBlockHull_linearEquiv e s x (w i) z).mpr
      (Set.mem_iInter.mp hz i)⟩

/-- The manuscript's coordinate-space form. The nearest-point construction
uses Euclidean norm internally; the conclusion is on the original ℝ^d coordinates. -/
theorem iidCoordinateHull_probability_upper {I : Type*} [Fintype I] [Nonempty I]
    (d r : ℕ) (hdr : d≤r) (x : I→Fin d→ℝ) (α : ℚ) (hα : 0≤α)
    (hdepth : ∀z,uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)≤α) :
    uniformCountingProbability (fun w:Fin r→Fin (d+1)→I=>
      (⋂i,iidBlockHull (d+1) x (w i)).Nonempty) ≤ (Nat.choose r d:ℚ)*α^(r-d) := by
  let e : (Fin d→ℝ)≃ₗ[ℝ]EuclideanSpace ℝ (Fin d) := (WithLp.linearEquiv 2 ℝ (Fin d→ℝ)).symm
  have h := iidBlockHull_probability_upper d r hdr (fun i=>e (x i)) α hα (by
    intro z
    have he : (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) (fun i=>e (x i)) b)=
        (fun b:Fin (d+1)→I=>e.symm z∈iidBlockHull (d+1) x b) := by
      funext b
      apply propext
      simpa only [e.apply_symm_apply] using iidBlockHull_linearEquiv e (d+1) x b (e.symm z)
    rw [he]
    exact hdepth (e.symm z))
  have he : (fun w:Fin r→Fin (d+1)→I=>(⋂i,iidBlockHull (d+1) (fun j=>e (x j)) (w i)).Nonempty)=
      (fun w:Fin r→Fin (d+1)→I=>(⋂i,iidBlockHull (d+1) x (w i)).Nonempty) := by
    funext w
    exact propext (iidBlockHull_intersection_linearEquiv e (d+1) r x w)
  rwa [he] at h

/-- The iid depth maximum and the intersection upper bound hold on the
original indexed configuration, without a general-position assumption. -/
theorem iidCoordinateHull_probability_upper_at_max {I : Type*} [Fintype I] [Nonempty I]
    (d r : ℕ) (hdr : d≤r) (x : I→Fin d→ℝ) :
    ∃z,(∀y,uniformCountingProbability (fun b:Fin (d+1)→I=>y∈iidBlockHull (d+1) x b)≤
        uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)) ∧
      uniformCountingProbability (fun w:Fin r→Fin (d+1)→I=>
        (⋂i,iidBlockHull (d+1) x (w i)).Nonempty) ≤ (Nat.choose r d:ℚ)*
          uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)^(r-d) := by
  obtain ⟨z,hz⟩ := uniformCountingProbability_exists_max (fun z b=>z∈iidBlockHull (d+1) x b)
  refine ⟨z,hz,iidCoordinateHull_probability_upper d r hdr x _ ?_ hz⟩
  unfold uniformCountingProbability
  positivity

end AsymptoticSierksma
