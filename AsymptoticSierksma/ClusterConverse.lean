module
public import AsymptoticSierksma.ClusterModel

/-! The cluster pattern has the common simplex barycenter, including in
dimension zero and when there are no corner copies. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Each corner group uses every color other than the center color. -/
theorem ClusterPattern.corner_surjective {d s : ℕ}
    {w : Option (Fin (d+1) × Fin s) → Option (Fin s)}
    (hw : ClusterPattern w) (i : Fin (d+1)) (c : Option (Fin s))
    (hc : c ≠ w none) : ∃ j, w (some (i,j)) = c := by
  let f : Option (Fin s) → Option (Fin s)
    | none => w none
    | some j => w (some (i,j))
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact False.elim ((hw i).2 j h.symm)
    | some j =>
      cases y with
      | none => exact False.elim ((hw i).2 j h)
      | some k => exact congrArg some ((hw i).1 h)
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hf c
  cases z with
  | none => exact False.elim (hc hz.symm)
  | some j => exact ⟨j,hz⟩

/-- Uniform barycentric weights on one chosen copy of each simplex corner. -/
def clusterCornerBarycenter {d s : ℕ} (j : Fin (d+1) → Fin s) :
    RealSimplex (Option (Fin (d+1) × Fin s)) := by
  classical
  refine ⟨fun l => ∑ i, if some (i,j i) = l then ((d+1 : ℕ) : ℝ)⁻¹ else 0, ?_, ?_⟩
  · intro l
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem clusterCornerBarycenter_support {d s : ℕ}
    (j : Fin (d+1) → Fin s)
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s)) (c : Option (Fin s))
    (hj : ∀ i, w (some (i,j i)) = c)
    (l : Option (Fin (d+1) × Fin s)) (hl : w l ≠ c) :
    (clusterCornerBarycenter j).val l = 0 := by
  classical
  change (∑ i, if some (i,j i) = l then ((d+1 : ℕ) : ℝ)⁻¹ else 0) = 0
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i hi
    exact False.elim (hl ((congrArg w hi).symm.trans (hj i)))
  · rfl

theorem clusterCornerBarycenter_image {d s : ℕ} (j : Fin (d+1) → Fin s) :
    affineSimplexMap (clusterPoints d s) (clusterCornerBarycenter j) =
      fun _ => ((d+1 : ℕ) : ℝ)⁻¹ := by
  classical
  funext k
  simp only [affineSimplexMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ l, (∑ i, if some (i,j i) = l then ((d+1 : ℕ) : ℝ)⁻¹ else 0) *
    clusterPoints d s l k) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    clusterPoints, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- Every cluster pattern is a successful coloring of the actual labeled
configuration. The common point is the barycenter of its simplex corners. -/
theorem success_of_clusterPattern {d s : ℕ}
    (w : Option (Fin (d+1) × Fin s) → Option (Fin s))
    (hw : ClusterPattern w) :
    SuccessfulColoring (Option (Fin (d+1) × Fin s)) (Option (Fin s))
      (affineSimplexMap (clusterPoints d s)) w := by
  classical
  have hex : ∀ c : Option (Fin s), ∃ x : RealSimplex (Option (Fin (d+1) × Fin s)),
      (∀ l, w l ≠ c → x.val l = 0) ∧
      affineSimplexMap (clusterPoints d s) x = fun _ => ((d+1 : ℕ) : ℝ)⁻¹ := by
    intro c
    by_cases hc : c = w none
    · subst c
      refine ⟨⟨Pi.single none 1, single_mem_stdSimplex ℝ _⟩, ?_, ?_⟩
      · intro l hl
        have hn : l ≠ none := fun h => hl (congrArg w h)
        simp [hn]
      · simp [affineSimplexMap, Pi.single_apply, ite_smul, clusterPoints]
    · choose j hj using fun i => hw.corner_surjective i c hc
      exact ⟨clusterCornerBarycenter j,
        fun l hl => clusterCornerBarycenter_support j w c hj l hl,
        clusterCornerBarycenter_image j⟩
  choose x hx himage using hex
  exact ⟨x,hx,fun c e => (himage c).trans (himage e).symm⟩

end AsymptoticSierksma
