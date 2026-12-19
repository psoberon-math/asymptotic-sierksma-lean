module
public import AsymptoticSierksma.SelectionHellyCoordinates
public import AsymptoticSierksma.SelectionProbabilityBasic
public import AsymptoticSierksma.SelectionProbabilityLimit
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The iid maximizing point is chosen once from the original configuration,
before varying the prime. The certified finite exposure bound and asymptotic
factorial estimate then give the manuscript's explicit constant at that point. -/
theorem selection_iid_depth_lower_of_finite_probability {I : Type*} [Fintype I] [Nonempty I]
    (d : ℕ) (x:I→Fin d→ℝ)
    (hfinite : ∀p:ℕ,p.Prime→d<p→∃L:ℕ,
      p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*L ∧
      (L:ℚ)*((p.factorial:ℚ)*((d+1).factorial:ℚ)^p)/((p*(d+1)).factorial:ℚ)≤
        uniformCountingProbability (fun w:Fin p→Fin (d+1)→I=>
          (⋂i,iidBlockHull (d+1) x (w i)).Nonempty)) :
    ∃z:Fin d→ℝ,(Nat.factorial (d+1):ℝ)≤(4*((d+1:ℕ):ℝ))^(d+1)*
      (uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b):ℝ) := by
  obtain ⟨z,hz⟩ := uniformCountingProbability_exists_max (fun z b=>z∈iidBlockHull (d+1) x b)
  let α : ℚ := uniformCountingProbability (fun b:Fin (d+1)→I=>z∈iidBlockHull (d+1) x b)
  have hα : 0≤α := uniformCountingProbability_nonneg _
  refine ⟨z,selection_constant_of_probability d (by exact_mod_cast hα) ?_⟩
  intro p hp hd
  obtain ⟨L,hL,hprob⟩ := hfinite p hp hd
  have hupper := iidCoordinateHull_probability_upper d p (Nat.le_of_lt hd) x α hα hz
  have hbound := hprob.trans hupper
  refine ⟨(L:ℝ),?_,?_⟩
  · exact_mod_cast hL
  · have hboundR := (Rat.cast_le (K:=ℝ)).mpr hbound
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow] using hboundR

end AsymptoticSierksma
