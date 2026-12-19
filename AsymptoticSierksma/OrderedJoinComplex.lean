module
public import AsymptoticSierksma.OrderedJoin
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

lemma succAbove_delete_comm {q : ℕ} (i : Fin (q+2)) (j : Fin (q+3))
    (h : j.val ≤ i.val) (k : Fin (q+1)) :
    j.succAbove (i.succAbove k) =
      i.succ.succAbove ((j.castLT (lt_of_le_of_lt h i.isLt)).succAbove k) := by
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLT, Fin.lt_def, not_true_eq_false]
    <;> omega

/-- Deleting two vertices in the two possible orders gives the same
increasingly ordered face. -/
theorem OrderedJoinFace.delete_delete {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+2) H) (i : Fin (q+2)) (j : Fin (q+3))
    (h : j.val ≤ i.val) :
    (σ.delete j).delete i =
      (σ.delete i.succ).delete (j.castLT (lt_of_le_of_lt h i.isLt)) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext
    intro k
    exact congrArg σ.positions (succAbove_delete_comm i j h k)
  · funext k
    exact congrArg σ.colors (succAbove_delete_comm i j h k)

/-- The genuine alternating deletion differential squares to zero. -/
theorem joinCoboundaryRaw_squared {F H : Type*} [Field F] [AddCommGroup H]
    {N q : ℕ} (u : OrderedJoinFace N q H → F) (σ : OrderedJoinFace N (q+2) H) :
    joinCoboundaryRaw F H (joinCoboundaryRaw F H u) σ = 0 := by
  classical
  simp only [joinCoboundaryRaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_product']
  let P := Fin (q+2) × Fin (q+3)
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congrArg Fin.castSucc (congrArg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp
    have hij' : j.val ≤ i.val := (Finset.mem_filter.mp hij).2
    rw [OrderedJoinFace.delete_delete σ i j hij']
    simp only [φ, Fin.val_castLT, Fin.val_succ, pow_succ]
    ring

/-- The orbit-cell cochain differential is an actual cochain complex. -/
theorem joinCoboundary_squared (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ) :
    (joinCoboundary F H N (q+1)).comp (joinCoboundary F H N q) = 0 := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext σ
  exact joinCoboundaryRaw_squared u σ

end AsymptoticSierksma
