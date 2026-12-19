module
public import AsymptoticSierksma.UniformTupleCup
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The finite recursive AW product is exactly the consecutive-face product
in its stated order, with adjacent factors sharing one endpoint. -/
theorem uniformTupleCup_eq_prod {F V : Type*} [Field F] (e n : ℕ)
    (u : Fin n → TupleCochain F V (e+1)) (c : Fin ((e+1)*n+1) → V) :
    uniformTupleCup e n u c=
      ∏ i : Fin n,u i (tupleSegment c ((e+1)*i.val) (e+1)
        (by have := Nat.mul_le_mul_left (e+1) (Nat.succ_le_of_lt i.isLt); nlinarith)) := by
  induction n with
  | zero => simp [uniformTupleCup]
  | succ n ih =>
    rw [uniformTupleCup,ih,Fin.prod_univ_succ]
    apply congrArg₂ (·*·)
    · rfl
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      funext j
      apply congrArg c
      apply Fin.ext
      simp only [tupleSegment,Fin.val_mk,Fin.val_succ]
      ring

end AsymptoticSierksma
