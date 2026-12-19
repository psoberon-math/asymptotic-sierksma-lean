module
public import Mathlib.LinearAlgebra.TensorProduct.Map
@[expose] public section
namespace AsymptoticSierksma
open scoped TensorProduct
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]
/-- Nilpotent difference of the tensor product of two unipotent operators. -/
def tensorDifference (A : Module.End F M) (B : Module.End F N) : Module.End F (M ⊗[F] N) :=
  TensorProduct.map (1+A) (1+B) - 1
end AsymptoticSierksma
