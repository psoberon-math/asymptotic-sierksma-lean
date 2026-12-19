module
public import AsymptoticSierksma.SelectionHellyProbability
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

theorem uniformCountingProbability_nonneg {Ω : Type*} [Fintype Ω] (P:Ω→Prop) :
    0≤uniformCountingProbability P := by
  unfold uniformCountingProbability
  positivity

theorem uniformCountingProbability_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P:Ω→Prop) :
    uniformCountingProbability P≤1 := by
  classical
  unfold uniformCountingProbability
  have hn : (0:ℚ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).mpr
  simpa only [one_mul] using (show (Fintype.card {ω //P ω}:ℚ)≤Fintype.card Ω from by
    exact_mod_cast Fintype.card_subtype_le P)

/-- Uniform finite probability is preserved by an actual bijection of sample spaces. -/
theorem uniformCountingProbability_equiv {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    (e : Ω≃Ψ) (P:Ψ→Prop) : uniformCountingProbability (fun ω=>P (e ω))=uniformCountingProbability P := by
  classical
  unfold uniformCountingProbability
  rw [Fintype.card_congr e,Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))]

end AsymptoticSierksma
