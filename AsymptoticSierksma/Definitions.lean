module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Coefficients of bivariate polynomials of degree less than `(p-1)/2`
in each variable. The coordinates are ordinary monomial coefficients. -/
abbrev PolyBox (p : ℕ) := Fin ((p - 1) / 2) × Fin ((p - 1) / 2) → ZMod p

/-- Ordinary evaluation of the coefficient array at `(x,y)`. -/
def evalBox (p : ℕ) (P : PolyBox p) (x y : ZMod p) : ZMod p :=
  ∑ i, ∑ j, P (i, j) * x ^ i.val * y ^ j.val

/-- Appendix A's actual pairing: the natural residue order, with weight
`x-y+1`. The sum is over `0 ≤ x < y < p`, not over all ordered pairs. -/
def pairing (p : ℕ) (P Q : PolyBox p) : ZMod p :=
  ∑ x : Fin p, ∑ y : Fin p,
    if x.val < y.val then
      ((x.val : ZMod p) - (y.val : ZMod p) + 1) *
        evalBox p P x.val y.val * evalBox p Q x.val y.val
    else 0

end AsymptoticSierksma
