module
public import AsymptoticSierksma.SelectionHellyProbability
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.SuccPred.Archimedean
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Even though the space of possible points is infinite, their depths take
only finitely many cardinal values. Thus the maximum iid depth is attained. -/
theorem uniformCountingProbability_exists_max {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [Nonempty X]
    (R : X→Ω→Prop) : ∃x,∀y,uniformCountingProbability (R y)≤uniformCountingProbability (R x) := by
  classical
  let count : X→ℕ := fun x=>Fintype.card {ω //R x ω}
  have hb : BddAbove (Set.range count) := ⟨Fintype.card Ω,by
    rintro _ ⟨x,rfl⟩
    exact Fintype.card_subtype_le _⟩
  obtain ⟨m,hm,hmax⟩ := hb.exists_isGreatest_of_nonempty (Set.range_nonempty count)
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,?_⟩
  intro y
  unfold uniformCountingProbability
  apply div_le_div_of_nonneg_right
  · exact_mod_cast (hx ▸ hmax (Set.mem_range_self y))
  · positivity

/-- The exposure bound for an actual finite family of closed convex sets. -/
theorem closedConvex_iid_probability_upper {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [Fintype Ω] [Nonempty Ω] (K : Ω→Set E)
    (hclosed : ∀ω,IsClosed (K ω)) (hconv : ∀ω,Convex ℝ (K ω))
    (r : ℕ) (hr : Module.finrank ℝ E≤r) (α : ℚ) (hα : 0≤α)
    (hdepth : ∀x,uniformCountingProbability (fun ω=>x∈K ω)≤α) :
    uniformCountingProbability (fun w:Fin r→Ω=>(⋂i,K (w i)).Nonempty) ≤
      (Nat.choose r (Module.finrank ℝ E):ℚ)*α^(r-Module.finrank ℝ E) := by
  apply exposed_selection_probability_upper r (Module.finrank ℝ E) _
    (fun x ω=>x∈K ω) (exposedNearestPoint K) _ α hα hdepth
  intro w hw
  obtain ⟨S,hS,hcover⟩ := exposedNearestPoint_witness K hclosed hconv r hr w hw
  exact ⟨S,hS,fun i _=>hcover i⟩

/-- A sampled block is its literal convex hull; repeated sampled labels are allowed. -/
def iidBlockHull {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (x : I→E) (b : Fin s→I) : Set E :=
  convexHull ℝ (Set.range (fun j=>x (b j)))

/-- The exact probability upper bound for iid blocks of d+1 original labels,
with the same α as the one-block covering probability. -/
theorem iidBlockHull_probability_upper {I : Type*} [Fintype I] [Nonempty I]
    (d r : ℕ) (hdr : d≤r) (x : I→EuclideanSpace ℝ (Fin d))
    (α : ℚ) (hα : 0≤α)
    (hdepth : ∀z,uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)≤α) :
    uniformCountingProbability (fun w:Fin r→Fin (d+1)→I=>
      (⋂i,iidBlockHull (d+1) x (w i)).Nonempty) ≤ (Nat.choose r d:ℚ)*α^(r-d) := by
  have h := closedConvex_iid_probability_upper (iidBlockHull (d+1) x)
    (fun b=>(Set.finite_range (fun j=>x (b j))).isClosed_convexHull ℝ)
    (fun b=>convex_convexHull ℝ _) r (by simpa using hdr) α hα hdepth
  simpa only [finrank_euclideanSpace_fin] using h

/-- The maximum-depth form used in the manuscript. Its chosen point is a
real point attaining the maximum; no artificial supremum or witness axiom occurs. -/
theorem iidBlockHull_probability_upper_at_max {I : Type*} [Fintype I] [Nonempty I]
    (d r : ℕ) (hdr : d≤r) (x : I→EuclideanSpace ℝ (Fin d)) :
    ∃z,(∀y,uniformCountingProbability (fun b:Fin (d+1)→I=>y∈iidBlockHull (d+1) x b)≤
        uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)) ∧
      uniformCountingProbability (fun w:Fin r→Fin (d+1)→I=>
        (⋂i,iidBlockHull (d+1) x (w i)).Nonempty) ≤ (Nat.choose r d:ℚ)*
          uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)^(r-d) := by
  obtain ⟨z,hz⟩ := uniformCountingProbability_exists_max (fun z b=>z∈iidBlockHull (d+1) x b)
  refine ⟨z,hz,iidBlockHull_probability_upper d r hdr x _ ?_ hz⟩
  unfold uniformCountingProbability
  positivity

end AsymptoticSierksma
