module

public import AsymptoticSierksma.TensorMatrix
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Distributing a tensor product over the finite sum in each factor. -/
theorem tensorMatrix_sum {F ι α β : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (A : β → Matrix α α F) :
    tensorMatrix (ι := ι) (∑ c, A c) =
      ∑ w : ι → β, (fun e f => ∏ i, A (w i) (e i) (f i)) := by
  ext e f
  simp only [tensorMatrix, Matrix.sum_apply, Finset.sum_apply]
  change (∏ i : ι, ∑ c : β, A c (e i) (f i)) =
    ∑ w : ι → β, ∏ i : ι, A (w i) (e i) (f i)
  exact Fintype.prod_sum (fun i : ι => fun c : β => A c (e i) (f i))

/-- Group the exponents of `2*k` variables into their consecutive pairs. -/
def pairExponentEquiv (a k : ℕ) :
    ((Fin k × Fin 2) → Fin a) ≃ (Fin k → Fin a × Fin a) where
  toFun e i := (e (i, 0), e (i, 1))
  invFun e i := ![(e i.1).1, (e i.1).2] i.2
  left_inv e := by
    funext i
    rcases i with ⟨i,j⟩
    fin_cases j <;> rfl
  right_inv e := by
    funext i
    rfl

end AsymptoticSierksma
