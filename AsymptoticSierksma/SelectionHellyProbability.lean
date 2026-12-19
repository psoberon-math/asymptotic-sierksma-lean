module
public import AsymptoticSierksma.SelectionHelly
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Uniform finite probability, defined by actual cardinalities of the event
and the full sample space. -/
def uniformCountingProbability {Ω : Type*} [Fintype Ω] (P : Ω→Prop) : ℚ := by
  classical
  exact (Fintype.card {ω //P ω}:ℚ)/Fintype.card Ω

/-- Once the displayed coordinates are exposed, the remaining independent
coordinates must each cover the point selected from the exposed values. -/
def ExposureEvent {Ω X : Type*} {r : ℕ} (R : X→Ω→Prop) (S : Finset (Fin r))
    (select : (S→Ω)→X) (w : Fin r→Ω) : Prop :=
  ∀i,i∉S→R (select (fun j=>w j)) (w i)

/-- Count the event by recording the exposed coordinates and then the
remaining covering choices. No selector may inspect an unexposed coordinate. -/
theorem exposureEvent_card_le {Ω X : Type*} [Fintype Ω] {r : ℕ}
    (R : X→Ω→Prop) (S : Finset (Fin r)) (select : (S→Ω)→X) :
    Fintype.card {w : Fin r→Ω //ExposureEvent R S select w} ≤
      ∑a:S→Ω,(Fintype.card {ω //R (select a) ω})^(r-S.card) := by
  classical
  let encode : {w : Fin r→Ω //ExposureEvent R S select w} →
      Σa:S→Ω,({i:Fin r //i∉S}→{ω //R (select a) ω}) :=
    fun w=>⟨(fun i=>w.val i),(fun i=>⟨w.val i,w.property i i.property⟩)⟩
  have hinj : Function.Injective encode := by
    intro w v h
    have ha := congrArg Sigma.fst h
    have hb := congrArg (fun q : Σa:S→Ω,({i:Fin r //i∉S}→{ω //R (select a) ω})=>
      fun i:{i:Fin r //i∉S}=>(q.2 i).val) h
    apply Subtype.ext
    funext i
    by_cases hi:i∈S
    · exact congrFun ha ⟨i,hi⟩
    · exact congrFun hb ⟨i,hi⟩
  have hcard := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_subtype_compl,
    Fintype.card_fin,Fintype.card_coe] using hcard

/-- A fixed d-index exposure costs only the (r-d) independent covering
probabilities. This is a finite counting proof of the conditional bound. -/
theorem exposureEvent_probability_le {Ω X : Type*} [Fintype Ω] [Nonempty Ω] {r : ℕ}
    (R : X→Ω→Prop) (S : Finset (Fin r)) (select : (S→Ω)→X)
    (α : ℚ) (hα : 0≤α) (hdepth : ∀x,uniformCountingProbability (R x)≤α) :
    uniformCountingProbability (ExposureEvent R S select)≤α^(r-S.card) := by
  classical
  have hn : (0:ℚ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card {w : Fin r→Ω //ExposureEvent R S select w}:ℚ) ≤
      (Fintype.card Ω:ℚ)^S.card*(α*(Fintype.card Ω:ℚ))^(r-S.card) := by
    have h := exposureEvent_card_le R S select
    calc
      _ ≤ ∑a:S→Ω,(Fintype.card {ω //R (select a) ω}:ℚ)^(r-S.card) := by exact_mod_cast h
      _ ≤ ∑_a:S→Ω,(α*(Fintype.card Ω:ℚ))^(r-S.card) := by
        apply Finset.sum_le_sum
        intro a ha
        apply pow_le_pow_left₀ (by positivity)
        exact (div_le_iff₀ hn).mp (hdepth (select a))
      _ = _ := by simp [Fintype.card_fun]
  have hSr : S.card≤r := by simpa using Finset.card_le_univ S
  have hpow : (Fintype.card Ω:ℚ)^S.card*(α*(Fintype.card Ω:ℚ))^(r-S.card)=
      α^(r-S.card)*(Fintype.card Ω:ℚ)^r := by
    rw [mul_pow]
    calc
      _ = α^(r-S.card)*((Fintype.card Ω:ℚ)^S.card*(Fintype.card Ω:ℚ)^(r-S.card)) := by ring
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hSr]
  unfold uniformCountingProbability
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (div_le_iff₀ (pow_pos hn r)).mpr (hpow ▸ hcard)

/-- The genuine finite union bound over exactly d exposed indices. -/
theorem exposed_selection_probability_upper {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    (r d : ℕ) (P : (Fin r→Ω)→Prop) (R : X→Ω→Prop)
    (select : (S : Finset (Fin r))→(S→Ω)→X)
    (hwitness : ∀w,P w→∃S:Finset (Fin r),S.card=d ∧ ExposureEvent R S (select S) w)
    (α : ℚ) (hα : 0≤α) (hdepth : ∀x,uniformCountingProbability (R x)≤α) :
    uniformCountingProbability P ≤ (Nat.choose r d:ℚ)*α^(r-d) := by
  classical
  let choices := (Finset.univ:Finset (Fin r)).powersetCard d
  let event : Finset (Fin r)→Finset (Fin r→Ω) := fun S=>Finset.univ.filter (ExposureEvent R S (select S))
  have hsub : Finset.univ.filter P ⊆ choices.biUnion event := by
    intro w hw
    obtain ⟨S,hS,hcover⟩ := hwitness w (Finset.mem_filter.mp hw).2
    exact Finset.mem_biUnion.mpr ⟨S,by simp [choices,hS],by simp [event,hcover]⟩
  have hcount : (Fintype.card {w //P w}:ℚ) ≤
      ∑S∈choices,(Fintype.card {w //ExposureEvent R S (select S) w}:ℚ) := by
    have hh := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    simpa only [event,Fintype.card_subtype,Nat.cast_sum] using (Nat.cast_le (α:=ℚ)).mpr hh
  have hn : (0:ℚ)<(Fintype.card Ω:ℚ)^r := pow_pos (by exact_mod_cast Fintype.card_pos) r
  calc
    uniformCountingProbability P ≤
        (∑S∈choices,(Fintype.card {w //ExposureEvent R S (select S) w}:ℚ))/(Fintype.card Ω:ℚ)^r := by
      unfold uniformCountingProbability
      simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      exact div_le_div_of_nonneg_right hcount hn.le
    _ = ∑S∈choices,uniformCountingProbability (ExposureEvent R S (select S)) := by
      simp only [Finset.sum_div,uniformCountingProbability,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    _ ≤ ∑_S∈choices,α^(r-d) := by
      apply Finset.sum_le_sum
      intro S hS
      have hSd : S.card=d := (Finset.mem_powersetCard.mp hS).2
      simpa only [hSd] using exposureEvent_probability_le R S (select S) α hα hdepth
    _ = _ := by simp [choices,Finset.card_powersetCard]

end AsymptoticSierksma
