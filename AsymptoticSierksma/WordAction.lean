module

public import AsymptoticSierksma.WordTranslation
public import AsymptoticSierksma.Compression

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The polynomial space with its ordinary monomial coefficient coordinates. -/
abbrev WordSpace (p k : ℕ) := WordExponent p k → ZMod p

/-- Simultaneous translation as an actual linear automorphism of the full
bounded polynomial space. Its inverse is translation by the negative amount. -/
def wordAction (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    WordSpace p k ≃ₗ[ZMod p] WordSpace p k :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (wordTranslationMatrix p k c))
    (Matrix.toLin' (wordTranslationMatrix p k (-c)))
    (by rw [← Matrix.toLin'_mul, ← wordTranslationMatrix_add, add_neg_cancel,
      wordTranslationMatrix_zero, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← wordTranslationMatrix_add, neg_add_cancel,
      wordTranslationMatrix_zero, Matrix.toLin'_one])

@[simp] theorem wordAction_toLinearMap (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    (wordAction p k c).toLinearMap = Matrix.toLin' (wordTranslationMatrix p k c) := rfl

@[simp] theorem wordAction_symm_toLinearMap (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    (wordAction p k c).symm.toLinearMap = Matrix.toLin' (wordTranslationMatrix p k (-c)) := rfl

/-- The actual polynomial translation action has period `p`. -/
theorem wordAction_pow_prime (p k : ℕ) [Fact p.Prime] :
    ((wordAction p k 1).toLinearMap)^p = 1 := by
  have h := congrArg
    (Matrix.toLinAlgEquiv' : Matrix (WordExponent p k) (WordExponent p k) (ZMod p) ≃ₐ[ZMod p]
      Module.End (ZMod p) (WordSpace p k))
    (wordTranslationMatrix_one_pow_prime p k)
  have hact : Matrix.toLinAlgEquiv' (wordTranslationMatrix p k 1) =
      (wordAction p k 1).toLinearMap := by
    ext v i
    rfl
  simpa only [map_pow, map_one, hact] using h

/-- The common compression theorem applies to the actual multivariate
polynomial action, with no representation-theoretic hypothesis. -/
theorem exists_word_compression (p k : ℕ) [Fact p.Prime] :
    let τ := wordAction p k 1
    let T := τ.toLinearMap - 1
    let C := Subquotient (LinearMap.range (T ^ ((p-1)/2)))
      (LinearMap.ker (T ^ (p - (p-1)/2)))
    ∃ (ι : C →ₗ[ZMod p] WordSpace p k) (π : WordSpace p k →ₗ[ZMod p] C),
      π.comp ι = LinearMap.id ∧
      ∀ L : Module.End (ZMod p) (WordSpace p k),
        π.comp ((cyclicTrace p τ L).comp ι) = 0 := by
  exact exists_cyclic_compression (Fact.out : p.Prime) (by omega)
    (wordAction p k 1) (wordAction_pow_prime p k)

end AsymptoticSierksma
