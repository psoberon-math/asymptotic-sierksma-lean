module
public import AsymptoticSierksma.Carry
public import AsymptoticSierksma.WordTensor

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Changing the predecessor changes the carry by two one-color terms. -/
theorem carry_change_cut (p : ℕ) [NeZero p] (v u x y : ZMod p) :
    carry p u x y = carry p v x y - carry p v u y + carry p v u x := by
  have h := carry_cocycle p v u x y
  linear_combination h

/-- Cut independence for any bilinear color array satisfying the actual
sum-of-colors relations. No invariance of the array is assumed. -/
theorem carry_pair_sum (p : ℕ) [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : ZMod p → ZMod p → M)
    (hrow : ∀ x, ∑ y : ZMod p, f x y = 0)
    (hcol : ∀ y, ∑ x : ZMod p, f x y = 0) (u : ZMod p) :
    (∑ x : ZMod p, ∑ y : ZMod p, carry p u x y • f x y) =
      ∑ x : ZMod p, ∑ y : ZMod p, if x.val < y.val then f x y else 0 := by
  simp_rw [carry_change_cut p (-1) u, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : ZMod p, ∑ y : ZMod p, carry p (-1) u y • f x y) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hcol, smul_zero, Finset.sum_const_zero]
  have h2 : (∑ x : ZMod p, ∑ y : ZMod p, carry p (-1) u x • f x y) = 0 := by
    simp only [← Finset.smul_sum, hrow, smul_zero, Finset.sum_const_zero]
  rw [h1, h2, sub_zero, add_zero]
  simp only [carry_neg_one, ite_smul, one_smul, zero_smul]

/-- A paired word with one pair prepended. -/
def pairWordCons {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K) :
    Fin (k+1) × Fin 2 → K :=
  fun ij => Fin.cases (![x,y] ij.2) (fun i => w (i,ij.2)) ij.1

@[simp]
theorem pairWordCons_zero {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K) (j : Fin 2) :
    pairWordCons x y w (0,j) = ![x,y] j := rfl

@[simp]
theorem pairWordCons_succ {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K)
    (i : Fin k) (j : Fin 2) : pairWordCons x y w (i.succ,j) = w (i,j) := rfl

/-- Split the first pair from the remaining word. -/
def pairWordConsEquiv (K : Type*) (k : ℕ) :
    (K × K) × (Fin k × Fin 2 → K) ≃ (Fin (k+1) × Fin 2 → K) where
  toFun z := pairWordCons z.1.1 z.1.2 z.2
  invFun w := ((w (0,0),w (0,1)),fun ij => w (ij.1.succ,ij.2))
  left_inv z := by rcases z with ⟨⟨x,y⟩,w⟩; rfl
  right_inv w := by
    funext ij
    rcases ij with ⟨i,j⟩
    cases i using Fin.cases with
    | zero => fin_cases j <;> rfl
    | succ i => rfl

/-- Summation by the first pair of colors. -/
theorem sum_pairWordCons {K M : Type*} [Fintype K] [AddCommMonoid M]
    (k : ℕ) (f : (Fin (k+1) × Fin 2 → K) → M) :
    (∑ w, f w) = ∑ x : K, ∑ y : K, ∑ w, f (pairWordCons x y w) := by
  rw [← Equiv.sum_comp (pairWordConsEquiv K k)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- The actual ordered Alexander--Whitney product of consecutive carry
triangles; the last vertex of each triangle is the next predecessor. -/
def rootedCarryProduct (p : ℕ) : (k : ℕ) → ZMod p → (Fin k × Fin 2 → ZMod p) → ZMod p
  | 0, _, _ => 1
  | k+1, u, w => carry p u (w (0,0)) (w (0,1)) *
      rootedCarryProduct p k (w (0,1)) (fun ij => w (ij.1.succ,ij.2))

@[simp]
theorem rootedCarryProduct_cons (p k : ℕ) (u x y : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    rootedCarryProduct p (k+1) u (pairWordCons x y w) =
      carry p u x y * rootedCarryProduct p k y w := rfl

@[simp]
theorem pairWordCons_update_tail {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) (i : Fin k × Fin 2) :
    pairWordCons x y (Function.update w i z) =
      Function.update (pairWordCons x y w) (i.1.succ,i.2) z := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => simp [Function.update_apply, Ne.symm (Fin.succ_ne_zero i.1)]
  | succ a => simp [Function.update_apply, Prod.ext_iff]

@[simp]
theorem pairWordCons_update_first {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) :
    Function.update (pairWordCons x y w) (0,0) z = pairWordCons z y w := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => fin_cases b <;> simp [Function.update_apply]
  | succ a => simp [Function.update_apply]

@[simp]
theorem pairWordCons_update_second {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) :
    Function.update (pairWordCons x y w) (0,1) z = pairWordCons x z w := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => fin_cases b <;> simp [Function.update_apply]
  | succ a => simp [Function.update_apply]

@[simp]
theorem pairWordCons_increasing (p k : ℕ) (x y : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    (∀ i : Fin (k+1), (pairWordCons x y w (i,0)).val < (pairWordCons x y w (i,1)).val) ↔
      x.val < y.val ∧ ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val := by
  simp [Fin.forall_fin_succ]

/-- Backwards summation of the ordered carry cup product. The conclusion
holds for every array satisfying the defining relation in each coordinate. -/
theorem rootedCarryProduct_sum (p k : ℕ) [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : (Fin k × Fin 2 → ZMod p) → M)
    (hrel : ∀ w i, (∑ x : ZMod p, f (Function.update w i x)) = 0) (u : ZMod p) :
    (∑ w, rootedCarryProduct p k u w • f w) =
      ∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then f w else 0 := by
  induction k generalizing u with
  | zero => simp [rootedCarryProduct]
  | succ k ih =>
    rw [sum_pairWordCons k, sum_pairWordCons k]
    simp_rw [rootedCarryProduct_cons, mul_smul, ← Finset.smul_sum]
    have htail (x y : ZMod p) :
        (∑ w, rootedCarryProduct p k y w • f (pairWordCons x y w)) =
          ∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
            f (pairWordCons x y w) else 0 := by
      apply ih (fun w => f (pairWordCons x y w))
      intro w i
      simpa only [pairWordCons_update_tail] using hrel (pairWordCons x y w) (i.1.succ,i.2)
    simp_rw [htail]
    let g : ZMod p → ZMod p → M := fun x y =>
      ∑ w : Fin k × Fin 2 → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then f (pairWordCons x y w) else 0
    have hrow (x : ZMod p) : ∑ y : ZMod p, g x y = 0 := by
      dsimp [g]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w hw
      by_cases h : ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
      · simp only [ite_eq_left h]
        simpa only [pairWordCons_update_second] using hrel (pairWordCons x 0 w) (0,1)
      · simp only [h, ite_false, Finset.sum_const_zero]
    have hcol (y : ZMod p) : ∑ x : ZMod p, g x y = 0 := by
      dsimp [g]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w hw
      by_cases h : ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
      · simp only [ite_eq_left h]
        simpa only [pairWordCons_update_first] using hrel (pairWordCons 0 y w) (0,0)
      · simp only [h, ite_false, Finset.sum_const_zero]
    change (∑ x, ∑ y, carry p u x y • g x y) = _
    rw [carry_pair_sum p g hrow hcol u]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [g]
    simp only [pairWordCons_increasing, ite_and]
    by_cases h : x.val < y.val
    · simp only [ite_eq_left h]
    · simp only [h, ite_false, Finset.sum_const_zero]

/-- The rooted winding cup power is exactly the evaluator's reference tensor. -/
theorem rootedCarryProduct_wordTensor (p k : ℕ) [Fact p.Prime] (u : ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p, rootedCarryProduct p k u w •
      wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
    ∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  exact rootedCarryProduct_sum p k _
    (wordTensor_sum_update (ZMod p) (Fin k × Fin 2) (ZMod p)) u

end AsymptoticSierksma
