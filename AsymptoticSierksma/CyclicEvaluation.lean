module
public import AsymptoticSierksma.FullEvaluation
public import AsymptoticSierksma.TensorPowerBound

/-!
# The cyclic evaluation lemma

This is the full algebraic lemma from Appendix A, in the equivalent
word-generator presentation: the coordinate-sum equations express descent
to the color space, the increasing-pair reference maps to the identity,
every cyclic norm vanishes, and each word has rank at most one.

The target dimension is at least `(p/4)^(2*k)`; the natural-number inequality
below is exactly that lower bound with denominators cleared. The proof uses
the actual common kernel/image quotient and a purely algebraic block estimate.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The cyclic evaluation lemma for every odd prime and every even number
`2*k` of tensor factors, including the quantitative rank bound. -/
theorem cyclic_evaluation (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      p ^ (2*k) ≤ 4 ^ (2*k) * n ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) :=
  cyclic_evaluation_of_dimension_bound p k hp (cyclicCompressionDimension_lower_bound p k hp)

end AsymptoticSierksma
