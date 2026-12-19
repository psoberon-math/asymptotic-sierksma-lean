module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
open Set Filter Topology
/-- Projecting the compact family of simplex witnesses gives a closed success
condition for every fixed coloring, including configurations with coincidences. -/
theorem isClosed_successfulColoring_family {X Y I C : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Fintype I] [Fintype C]
    (f : X → RealSimplex I → Y) (hf : Continuous (Function.uncurry f)) (w : I → C) :
    IsClosed {x | SuccessfulColoring I C (f x) w} := by
  let T := X × (C → RealSimplex I)
  let S : Set T := {u | (∀ c i, w i ≠ c → (u.2 c).val i = 0) ∧
    ∀ c e, f u.1 (u.2 c) = f u.1 (u.2 e)}
  have hw (c : C) (i : I) : Continuous (fun u : T => (u.2 c).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp ((continuous_apply c).comp continuous_snd))
  have he (c : C) : Continuous (fun u : T => f u.1 (u.2 c)) :=
    hf.comp (continuous_fst.prodMk ((continuous_apply c).comp continuous_snd))
  have hclosed : IsClosed S := by
    apply IsClosed.inter
    · change IsClosed {u : T | ∀ c i, w i ≠ c → (u.2 c).val i = 0}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun c => isClosed_iInter (fun i =>
        isClosed_iInter (fun _ : w i ≠ c => isClosed_eq (hw c i) continuous_const)))
    · change IsClosed {u : T | ∀ c e, f u.1 (u.2 c) = f u.1 (u.2 e)}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun c => isClosed_iInter (fun e => isClosed_eq (he c) (he e)))
  have h := isClosedMap_fst_of_compactSpace S hclosed
  convert h using 1
  ext x
  constructor
  · rintro ⟨a,ha,hb⟩
    exact ⟨(x,a),⟨ha,hb⟩,rfl⟩
  · rintro ⟨⟨_,a⟩,h,rfl⟩
    exact ⟨a,h⟩

/-- Near a configuration every successful coloring is already successful at
the configuration. The simultaneous neighborhood uses finiteness of the colors. -/
theorem eventually_successfulColorings_subset {X Y I C : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Fintype I] [Fintype C]
    (f : X → RealSimplex I → Y) (hf : Continuous (Function.uncurry f)) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ w : I → C, SuccessfulColoring I C (f y) w → SuccessfulColoring I C (f x) w := by
  apply Filter.eventually_all.mpr
  intro w
  by_cases h : SuccessfulColoring I C (f x) w
  · exact Eventually.of_forall (fun _ _ => h)
  · have hm : ∀ᶠ y in 𝓝 x, ¬ SuccessfulColoring I C (f y) w :=
      (isClosed_successfulColoring_family f hf w).isOpen_compl.mem_nhds h
    exact hm.mono (fun _ hy hs => (hy hs).elim)

theorem continuous_uncurry_affineSimplexMap {I E : Type*} [Fintype I]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] :
    Continuous (Function.uncurry (@affineSimplexMap I E _ _ _)) := by
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_simplex_coordinate I i).comp continuous_snd).smul
      ((continuous_apply i).comp continuous_fst)

theorem isClosed_affine_successfulColoring {I C E : Type*} [Fintype I] [Fintype C]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (w : I → C) :
    IsClosed {x : I → E | SuccessfulColoring I C (affineSimplexMap x) w} :=
  isClosed_successfulColoring_family _ continuous_uncurry_affineSimplexMap w

theorem eventually_affine_successfulColorings_subset {I C E : Type*} [Fintype I] [Fintype C]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x : I → E) :
    ∀ᶠ y in 𝓝 x, ∀ w : I → C, SuccessfulColoring I C (affineSimplexMap y) w →
      SuccessfulColoring I C (affineSimplexMap x) w :=
  eventually_successfulColorings_subset _ continuous_uncurry_affineSimplexMap x
end AsymptoticSierksma
