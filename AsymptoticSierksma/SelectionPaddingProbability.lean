module
public import AsymptoticSierksma.SelectionPaddingCount
public import AsymptoticSierksma.SelectionHellyProbability
public import Mathlib.Analysis.Convex.Hull
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
set_option maxHeartbeats 300000
attribute [local instance] Classical.propDecidable

/-- Meeting event for independent ordered samples of `s` vertices in each block. -/
def iidHullMeeting {I E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r s : ℕ} (x : I → E) (w : Fin r × Fin s → I) : Prop :=
  ∃ z, ∀ c : Fin r,
    z ∈ convexHull ℝ (Set.range (fun j : Fin s => x (w (c,j))))

/-- Label permutations act by genuine bijections on the iid sample space. -/
def permuteIidSample {I J : Type*} (π : Equiv.Perm J) : Equiv.Perm (J → I) where
  toFun w := w ∘ π.symm
  invFun w := w ∘ π
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

/-- The padded blocks contain the original blocks, so their convex hulls
retain the same common point. Internal and external block orders are immaterial. -/
theorem padded_hulls_meet {I O A E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r s : ℕ} (x : I → E) (w : Fin r × Fin s → I)
    (b : O ⊕ A ≃ Fin r × Fin s) (c : O → Fin r)
    (π : Equiv.Perm (Fin r × Fin s)) (σ : Equiv.Perm (Fin r))
    (hπ : ∀ i, (π (b (Sum.inl i))).1 = σ (c i))
    (hmeet : ∃ z, ∀ a, z ∈ convexHull ℝ
      ((fun i => x (w (b (Sum.inl i)))) '' {i | c i = a})) :
    iidHullMeeting x (permuteIidSample π w) := by
  obtain ⟨z,hz⟩ := hmeet
  refine ⟨z, fun a => (convexHull_mono ?_) (hz (σ.symm a))⟩
  rintro y ⟨i,hi,rfl⟩
  refine ⟨(π (b (Sum.inl i))).2, ?_⟩
  have he : (a,(π (b (Sum.inl i))).2) = π (b (Sum.inl i)) := by
    apply Prod.ext
    · change c i = σ.symm a at hi
      rw [hπ,hi,Equiv.apply_symm_apply]
    · rfl
  simp only [permuteIidSample,Equiv.coe_fn_mk,Function.comp_apply,he,
    Equiv.symm_apply_apply]

/-- Finite padding plus exchangeability. The hypothesis counts distinct
unordered partitions on the old labels; the conclusion is the actual iid
meeting probability, with the full factorial denominator. -/
theorem padding_exchangeable_probability_lower {I O A E : Type*}
    [Fintype I] [Nonempty I] [Fintype O] [Fintype A]
    [AddCommMonoid E] [Module ℝ E]
    (r s L : ℕ) (hs : 0 < s)
    (b : O ⊕ A ≃ Fin r × Fin s) (x : I → E)
    (hlocal : ∀ w : Fin r × Fin s → I,
      ∃ Q : Finset (Setoid O), L ≤ Q.card ∧
        ∀ q ∈ Q, ∃ c : O → Fin r,
          Setoid.ker c = q ∧ (∀ a, Fintype.card {i //c i = a} ≤ s) ∧
          ∃ z, ∀ a, z ∈ convexHull ℝ
            ((fun i => x (w (b (Sum.inl i)))) '' {i |c i = a})) :
    (L : ℚ) * ((r.factorial : ℚ) * (s.factorial : ℚ)^r) /
        ((r*s).factorial : ℚ) ≤ uniformCountingProbability (iidHullMeeting (r := r) (s := s) x) := by
  classical
  haveI : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hcard : Fintype.card O + Fintype.card A = r*s := by
    simpa using Fintype.card_congr b
  have hB (w : Fin r × Fin s → I) :
      L * r.factorial * s.factorial^r ≤
        Nat.card {π : Equiv.Perm (Fin r × Fin s) //
          iidHullMeeting x (permuteIidSample π w)} := by
    obtain ⟨Q,hL,hQ⟩ := hlocal w
    choose c hc using fun q : Q => hQ q.val q.property
    choose e he using fun q : Q =>
      exists_padded_block_equiv (E := A) s (c q) (hc q).2.1 (by simpa using hcard)
    let π (q : Q) : Equiv.Perm (Fin r × Fin s) := b.symm.trans (e q)
    have hπ (q : Q) (i : O) : (π q (b (Sum.inl i))).1 = c q i := by
      simpa only [π,Equiv.trans_apply,Equiv.symm_apply_apply] using he q i
    have hdistinct (q q' : Q) (h : Setoid.ker (fun j => (π q j).1) =
        Setoid.ker (fun j => (π q' j).1)) : q = q' := by
      apply Subtype.ext
      rw [←(hc q).1,←(hc q').1]
      apply Setoid.ext
      intro i j
      have hrel : (π q (b (Sum.inl i))).1 = (π q (b (Sum.inl j))).1 ↔
          (π q' (b (Sum.inl i))).1 = (π q' (b (Sum.inl j))).1 := by
        change (Setoid.ker (fun j => (π q j).1)).r _ _ ↔
          (Setoid.ker (fun j => (π q' j).1)).r _ _
        rw [h]
      change c q i = c q j ↔ c q' i = c q' j
      simpa only [hπ] using hrel
    have hg (q : Q) (σ : Equiv.Perm (Fin r)) (τ : Fin r → Equiv.Perm (Fin s)) :
        iidHullMeeting x (permuteIidSample ((π q).trans (blockSlotPermutation σ τ)) w) := by
      apply padded_hulls_meet x w b (c q) _ σ
      · intro i
        change σ (π q (b (Sum.inl i))).1 = σ (c q i)
        rw [hπ]
      · exact (hc q).2.2
    have hh := balanced_realizations_fin_card_lower r s π hdistinct
      (fun π => iidHullMeeting x (permuteIidSample π w)) hg
    have hL' : L ≤ Fintype.card Q := by simpa only [Fintype.card_coe Q] using hL
    exact (Nat.mul_le_mul_right (s.factorial^r) (Nat.mul_le_mul_right r.factorial hL')).trans hh
  have hd := exchangeable_sample_card_lower
    (fun π : Equiv.Perm (Fin r × Fin s) => permuteIidSample (I := I) π)
    (iidHullMeeting x) (L * r.factorial * s.factorial^r) (fun w => by
      rw [← Nat.card_eq_fintype_card]
      exact hB w)
  have hn : (0 : ℚ) < Fintype.card (Fin r × Fin s → I) := by
    exact_mod_cast Fintype.card_pos
  have hf : (0 : ℚ) < (r*s).factorial := by exact_mod_cast Nat.factorial_pos (r*s)
  unfold uniformCountingProbability
  apply (div_le_div_iff₀ hf hn).mpr
  have hdNat : Fintype.card (Fin r × Fin s → I) *
      (L * r.factorial * s.factorial^r) ≤ (r*s).factorial *
        Fintype.card {w : Fin r × Fin s → I //iidHullMeeting x w} := by
    simpa only [Fintype.card_perm,Fintype.card_prod,Fintype.card_fin] using hd
  have hd' : (Fintype.card (Fin r × Fin s → I) : ℚ) *
      ((L : ℚ) * r.factorial * (s.factorial : ℚ)^r) ≤
      ((r*s).factorial : ℚ) *
        Fintype.card {w : Fin r × Fin s → I //iidHullMeeting x w} := by
    exact_mod_cast hdNat
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hd'

end AsymptoticSierksma
