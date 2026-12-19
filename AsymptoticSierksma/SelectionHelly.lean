module
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An actual nearest point to the origin; its membership is part of the condition. -/
def IsNearestOrigin (K : Set E) (z : E) : Prop := z∈K ∧ ∀y∈K,‖z‖≤‖y‖

/-- A deterministic selector depending only on the displayed set. Empty sets
have the harmless default zero; every use below proves actual nearest-point data. -/
def nearestOrigin (K : Set E) : E := by
  classical
  exact if h : ∃z,IsNearestOrigin K z then Classical.choose h else 0

theorem nearestOrigin_spec {K : Set E} (h : ∃z,IsNearestOrigin K z) :
    IsNearestOrigin K (nearestOrigin K) := by
  rw [nearestOrigin,dif_pos h]
  exact Classical.choose_spec h

theorem IsNearestOrigin.unique {K : Set E} (hK : Convex ℝ K) {z w : E}
    (hz : IsNearestOrigin K z) (hw : IsNearestOrigin K w) : z=w := by
  by_contra hne
  have hmem : (1/2:ℝ) • z+(1/2:ℝ) • w∈K :=
    hK hz.1 hw.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := norm_combo_lt_of_ne (le_refl ‖z‖) (hw.2 z hz.1) hne
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  exact (not_lt_of_ge (hz.2 _ hmem)) hlt

theorem nearestOrigin_eq {K : Set E} (hK : Convex ℝ K) {z : E}
    (hz : IsNearestOrigin K z) : nearestOrigin K=z :=
  (nearestOrigin_spec ⟨z,hz⟩).unique hK hz

theorem exists_nearestOrigin [CompleteSpace E] {K : Set E}
    (hK : IsClosed K) (hconv : Convex ℝ K) (hne : K.Nonempty) :
    ∃z,IsNearestOrigin K z := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv (0:E)
  refine ⟨z,hz,?_⟩
  intro y hy
  simp only [zero_sub,norm_neg] at he
  rw [he]
  have hb : BddBelow (Set.range (fun w:K=>‖(w:E)‖)) :=
    ⟨0,by rintro _ ⟨w,rfl⟩;exact norm_nonneg _⟩
  exact ciInf_le hb ⟨y,hy⟩

/-- Helly applied to the hulls and the open ball below the minimum norm
produces at most d hulls determining the same nearest point. This also covers
minimum zero, since the radius-zero open ball is empty. -/
theorem helly_nearestOrigin_witness [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (K : ι→Set E) (hconv : ∀i,Convex ℝ (K i))
    (z : E) (hz : IsNearestOrigin (⋂i,K i) z) :
    ∃S:Finset ι,S.card≤Module.finrank ℝ E ∧ IsNearestOrigin (⋂i∈S,K i) z := by
  classical
  let F : Option ι→Set E := fun o=>match o with
    | none=>Metric.ball 0 ‖z‖
    | some i=>K i
  have hFconv : ∀o,Convex ℝ (F o) := by
    intro o
    cases o with
    | none => exact convex_ball 0 ‖z‖
    | some i => exact hconv i
  have hFempty : ¬(⋂o,F o).Nonempty := by
    rintro ⟨y,hy⟩
    have hyK : y∈⋂i,K i := Set.mem_iInter.mpr fun i=>Set.mem_iInter.mp hy (some i)
    have hyball : ‖y‖<‖z‖ := by
      have := Set.mem_iInter.mp hy none
      simpa only [F,Metric.mem_ball,dist_zero_right] using this
    exact (not_lt_of_ge (hz.2 y hyK)) hyball
  obtain ⟨J,hJcard,hJempty⟩ : ∃J:Finset (Option ι),J.card≤Module.finrank ℝ E+1 ∧
      ¬(⋂o∈J,F o).Nonempty := by
    by_contra! h
    apply hFempty
    have hh := Convex.helly_theorem' (s:=Finset.univ) (fun o _=>hFconv o)
      (fun J _ hJ=>h J hJ)
    simpa only [Finset.mem_univ,Set.iInter_true] using hh
  have hnone : none∈J := by
    by_contra hn
    apply hJempty
    refine ⟨z,Set.mem_iInter.mpr fun o=>Set.mem_iInter.mpr fun ho=>?_⟩
    cases o with
    | none => exact (hn ho).elim
    | some i => exact Set.mem_iInter.mp hz.1 i
  let S : Finset ι := Finset.univ.filter (fun i=>some i∈J)
  have hJS : J=insert none (S.image Option.some) := by
    ext o
    cases o <;> simp [S,hnone]
  have hcard : S.card≤Module.finrank ℝ E := by
    have hi : Function.Injective (@Option.some ι) := Option.some_injective ι
    rw [hJS,Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ hi] at hJcard
    omega
  refine ⟨S,hcard,?_,?_⟩
  · exact Set.mem_iInter.mpr fun i=>Set.mem_iInter.mpr fun _=>Set.mem_iInter.mp hz.1 i
  · intro y hy
    by_contra! hlt
    apply hJempty
    refine ⟨y,Set.mem_iInter.mpr fun o=>Set.mem_iInter.mpr fun ho=>?_⟩
    cases o with
    | none => simpa only [F,Metric.mem_ball,dist_zero_right] using hlt
    | some i =>
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hy i) (by simp [S,ho])

/-- The witness may be padded to exactly d hulls. Its nearest point is still
z, so exposing this set of indices exposes all data needed to select z. -/
theorem helly_nearestOrigin_witness_exact [FiniteDimensional ℝ E]
    (r : ℕ) (hr : Module.finrank ℝ E≤r) (K : Fin r→Set E)
    (hconv : ∀i,Convex ℝ (K i)) (z : E) (hz : IsNearestOrigin (⋂i,K i) z) :
    ∃S:Finset (Fin r),S.card=Module.finrank ℝ E ∧ nearestOrigin (⋂i∈S,K i)=z := by
  classical
  obtain ⟨S,hcard,hmin⟩ := helly_nearestOrigin_witness K hconv z hz
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hcard
    (by simpa only [Finset.card_univ,Fintype.card_fin] using hr)
  refine ⟨T,hT,nearestOrigin_eq (convex_iInter fun i=>convex_iInter fun _=>hconv i) ⟨?_,?_⟩⟩
  · exact Set.mem_iInter.mpr fun i=>Set.mem_iInter.mpr fun _=>Set.mem_iInter.mp hz.1 i
  · intro y hy
    exact hmin.2 y (Set.mem_iInter.mpr fun i=>Set.mem_iInter.mpr fun hi=>
      Set.mem_iInter.mp (Set.mem_iInter.mp hy i) (hST hi))

/-- The exposed point uses only the chosen block values, never the hidden blocks. -/
def exposedNearestPoint {Ω : Type*} {ι : Type*} (K : Ω→Set E)
    (S : Finset ι) (a : S→Ω) : E := nearestOrigin (⋂i:S,K (a i))

/-- Every intersecting family has an exactly-d exposed witness whose selected
point lies in every hull, including all unexposed hulls. -/
theorem exposedNearestPoint_witness [FiniteDimensional ℝ E] [CompleteSpace E]
    {Ω : Type*} (K : Ω→Set E) (hclosed : ∀ω,IsClosed (K ω))
    (hconv : ∀ω,Convex ℝ (K ω)) (r : ℕ) (hr : Module.finrank ℝ E≤r)
    (w : Fin r→Ω) (hne : (⋂i,K (w i)).Nonempty) :
    ∃S:Finset (Fin r),S.card=Module.finrank ℝ E ∧
      ∀i,exposedNearestPoint K S (fun j=>w j)∈K (w i) := by
  classical
  obtain ⟨z,hz⟩ := exists_nearestOrigin (isClosed_iInter fun i=>hclosed (w i))
    (convex_iInter fun i=>hconv (w i)) hne
  obtain ⟨S,hS,he⟩ := helly_nearestOrigin_witness_exact r hr (fun i=>K (w i))
    (fun i=>hconv (w i)) z hz
  refine ⟨S,hS,?_⟩
  have hset : (⋂j:S,K (w j))=(⋂i∈S,K (w i)) := by ext x;simp
  intro i
  rw [exposedNearestPoint,hset,he]
  exact Set.mem_iInter.mp hz.1 i

end AsymptoticSierksma
