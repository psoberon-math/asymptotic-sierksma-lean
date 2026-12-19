module
public import AsymptoticSierksma.OrderedJoin
public import Mathlib.Logic.Equiv.Prod
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section TensorSums
variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I]

/-- A coefficient independent of one color has zero tensor sum, by the
actual sum-of-colors relation in that tensor factor. -/
theorem independent_color_tensor_sum_eq_zero (i : I) (f : (I → H) → F)
    (hf : ∀ w x, f (Function.update w i x) = f w) :
    (∑ w : I → H, f w • wordTensor F I H w) = 0 := by
  classical
  let e := Equiv.funSplitAt i H
  rw [← Equiv.sum_comp e.symm (fun w => f w • wordTensor F I H w)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r hr
  let w := e.symm (0,r)
  have he (x : H) : e.symm (x,r) = Function.update w i x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [w,e,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [w,e,Equiv.funSplitAt,Equiv.piSplitAt,hj]
  simp_rw [he, hf]
  rw [← Finset.smul_sum, wordTensor_sum_update, smul_zero]

end TensorSums

section Roots
variable (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]

/-- Rooting fixes the actual first position to color zero and sums the
remaining color words in the literal tensor power. -/
def rootedTensor (b : ℕ) : OrderedJoinCochain F H b b →ₗ[F] ColorTensor F (Fin b) H where
  toFun u := ∑ w : Fin b → H, u (OrderedJoinFace.top (Fin.cons (0 : H) w)) • wordTensor F (Fin b) H w
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem rootedTensor_apply (b : ℕ) (u : OrderedJoinCochain F H b b) :
    rootedTensor F H b u =
      ∑ w : Fin b → H, u (OrderedJoinFace.top (Fin.cons (0 : H) w)) • wordTensor F (Fin b) H w := rfl

omit [Fintype H] in
/-- Changing the color of a deleted nonroot vertex cannot change that face. -/
theorem delete_nonroot_update (b : ℕ) (w : Fin (b+1) → H) (i : Fin (b+1)) (x : H) :
    (OrderedJoinFace.top (Fin.cons (0 : H) (Function.update w i x))).delete i.succ =
      (OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ := by
  apply OrderedJoinFace.ext
  · rfl
  · funext j
    change Fin.cons (α := fun _ : Fin (b+2) => H) 0 (Function.update w i x) (i.succ.succAbove j) =
      Fin.cons (α := fun _ : Fin (b+2) => H) 0 w (i.succ.succAbove j)
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.succ_succAbove_succ, Fin.cons_succ]
      exact Function.update_of_ne (Fin.succAbove_ne i j) x w

/-- Every nonroot summand of the rooted coboundary vanishes, with its
actual alternating sign left in place. -/
theorem rooted_nonroot_deletion_eq_zero (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) (i : Fin (b+1)) :
    (∑ w : Fin (b+1) → H,
      ((-1 : F)^i.succ.val * v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ)) •
        wordTensor F (Fin (b+1)) H w) = 0 := by
  apply independent_color_tensor_sum_eq_zero F H (Fin (b+1)) i
  intro w x
  rw [delete_nonroot_update]

/-- Free simultaneous-translation orbits of nonempty words are parameterized
by the first color and the remaining differences from it. -/
def rootedOrbitEquiv (b : ℕ) : H × (Fin b → H) ≃ (Fin (b+1) → H) where
  toFun tr := Fin.cons tr.1 (fun i => tr.2 i+tr.1)
  invFun w := (w 0, fun i => w i.succ-w 0)
  left_inv := by intro tr; cases tr; simp
  right_inv := by intro w; funext i; cases i using Fin.cases <;> simp

omit [Fintype H] in
@[simp]
theorem rootedOrbitEquiv_apply (b : ℕ) (t : H) (r : Fin b → H) :
    rootedOrbitEquiv H b (t,r) = fun i => Fin.cons (α := fun _ : Fin (b+1) => H) 0 r i+t := by
  funext i
  cases i using Fin.cases <;> simp [rootedOrbitEquiv]

/-- An invariant weighted sum over nonempty color words is a genuine cyclic
norm, with the orbit representatives rooted in their first tensor factor. -/
theorem invariant_tensor_sum_eq_norm (b : ℕ) (f : (Fin (b+1) → H) → F)
    (hf : ∀ w t, f (fun i => w i+t) = f w) :
    (∑ w, f w • wordTensor F (Fin (b+1)) H w) =
      ∑ t : H, colorTensorTranslation F H (Fin (b+1)) t
        (∑ r : Fin b → H, f (Fin.cons (0 : H) r) •
          wordTensor F (Fin (b+1)) H (Fin.cons (0 : H) r)) := by
  rw [← Equiv.sum_comp (rootedOrbitEquiv H b)
    (fun w => f w • wordTensor F (Fin (b+1)) H w)]
  simp only [Fintype.sum_prod_type, rootedOrbitEquiv_apply, hf,
    map_sum, map_smul, colorTensorTranslation_wordTensor]

omit [Fintype H] in
/-- Deletion of the rooted vertex leaves precisely the unrooted color word;
translation of that word is translation of this actual codimension-one face. -/
theorem root_deleted_translate (b : ℕ) (w : Fin (b+1) → H) (t : H) :
    (OrderedJoinFace.top (Fin.cons (0 : H) (fun i => w i+t))).delete 0 =
      ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0).translate t := by
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    simp [OrderedJoinFace.delete, OrderedJoinFace.top, OrderedJoinFace.translate]

omit [Fintype H] in
/-- The invariant quotient cochain supplies exactly the invariant
coefficient required in the orbit decomposition. -/
theorem root_deleted_coefficient_invariant (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) (w : Fin (b+1) → H) (t : H) :
    v ((OrderedJoinFace.top (Fin.cons (0 : H) (fun i => w i+t))).delete 0) =
      v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0) := by
  rw [root_deleted_translate]
  exact v.property _ t

/-- Expanding the actual differential leaves only the positive-sign root
face; every other deletion vanishes by the color relation. -/
theorem rooted_coboundary_eq_root_deletion (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) :
    rootedTensor F H (b+1) (joinCoboundary F H (b+1) b v) =
      ∑ w : Fin (b+1) → H,
        v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete 0) •
          wordTensor F (Fin (b+1)) H w := by
  rw [rootedTensor_apply]
  simp only [joinCoboundary_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul]
  have hz : (∑ i : Fin (b+1), ∑ w : Fin (b+1) → H,
      ((-1 : F)^i.succ.val * v ((OrderedJoinFace.top (Fin.cons (0 : H) w)).delete i.succ)) •
        wordTensor F (Fin (b+1)) H w) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact rooted_nonroot_deletion_eq_zero F H b v i
  rw [hz, add_zero]

/-- The root of every actual quotient coboundary is a norm. This is uniform
in the field and finite color group, and includes all positive dimensions. -/
theorem rooted_coboundary_is_norm (b : ℕ)
    (v : OrderedJoinCochain F H (b+1) b) :
    ∃ z : ColorTensor F (Fin (b+1)) H,
      rootedTensor F H (b+1) (joinCoboundary F H (b+1) b v) =
        ∑ t : H, colorTensorTranslation F H (Fin (b+1)) t z := by
  rw [rooted_coboundary_eq_root_deletion]
  exact ⟨_, invariant_tensor_sum_eq_norm F H b _ (root_deleted_coefficient_invariant F H b v)⟩

end Roots
end AsymptoticSierksma
