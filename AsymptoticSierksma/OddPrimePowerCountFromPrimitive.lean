module

public import AsymptoticSierksma.OddCharacterReference
public import AsymptoticSierksma.SupportedProductCount
public import AsymptoticSierksma.CountSpecialization

/-! The canonical odd prime-power count, requiring only the actual geometric
relative primitive of the explicit original character reference. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

abbrev oddReferenceDimension (p m d : ℕ) [Fact p.Prime] : ℕ :=
  ∑i,pairedMultiplicity (oddOrderedCharacterLead p m d) i

/-- All finite character, staircase, support, and partition-count steps are
certified here. The sole geometric input is an invariant list primitive on
actual zero-free original faces. -/
theorem odd_primePower_count_of_zeroFree_list_primitive (p m d : ℕ) [Fact p.Prime]
    (hp : 2<p) (hm : 0<m) {D : Type*}
    (f : RealSimplex (Fin (oddReferenceDimension p m d+1)) → D → ℝ)
    (φ : List (Fin (oddReferenceDimension p m d+1) × (Fin m → ZMod p)) → ZMod p)
    (hinv : ∀σ : OrderedJoinFace (oddReferenceDimension p m d)
        (oddReferenceDimension p m d-1) (Fin m → ZMod p),
      zeroFreeOrderedFace (oddReferenceDimension p m d) f _ σ →
        ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ : OrderedJoinFace (oddReferenceDimension p m d)
        (oddReferenceDimension p m d) (Fin m → ZMod p),
      zeroFreeOrderedFace (oddReferenceDimension p m d) f _ σ →
        oddCharacterReference p m d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    (p^m)^((p^m-1)*(d+1)) ≤
      4^((p^m-1)*(d+1)) * Nat.factorial (p^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p m d) *
          tverbergPartitionCount (oddReferenceDimension p m d) (p^m) f := by
  have hN : 0<oddReferenceDimension p m d := by
    rw [show oddReferenceDimension p m d=2*oddCharacterLength p m d from
      sum_pairedMultiplicity (oddOrderedCharacterLead p m d)]
    exact Nat.mul_pos (by omega) (oddCharacterLength_pos p m d hp hm)
  have h := odd_product_count_of_zeroFree_list_primitive p m hp
    (choiceMultiplicity (oddOrderedCharacterLead p m d))
    (oddOrderedCharacterLead_count_pos p m d hp) hN f (oddCharacterReference p m d) φ
    hinv hprimitive (fun _ => oddCharacterReferenceScalar p m d)
    (fun _ => oddCharacterReferenceScalar_ne_zero p m d) (by
      intro t
      rw [productRoot_shiftedStaircase]
      exact oddCharacterReference_root_shifted p m d hp hm t)
  rw [primePower_partition_count_eq] at h
  have hmult : Nat.multinomial Finset.univ (pairedMultiplicity (oddOrderedCharacterLead p m d)) =
      Nat.multinomial Finset.univ (manuscriptDegrees p m d) :=
    congrArg (Nat.multinomial Finset.univ) (oddReferenceDegrees_eq p m d hp)
  have hpow : 4^oddReferenceDimension p m d=4^((p^m-1)*(d+1)) :=
    congrArg (fun n => 4^n) (oddReferenceTotalDegree p m d hp)
  calc
    _ = (p^m)^oddReferenceDimension p m d :=
      congrArg (fun n => (p^m)^n) (oddReferenceTotalDegree p m d hp).symm
    _ ≤ _ := h
    _ = _ := by rw [hmult,hpow];ring

/-- The same canonical theorem on precisely the original manuscript simplex,
with color labels already converted to Fin(p^m). -/
theorem odd_primePower_count_of_zeroFree_list_primitive_exact (p m d : ℕ) [Fact p.Prime]
    (hp : 2<p) (hm : 0<m) {D : Type*}
    (f : RealSimplex (Fin ((p^m-1)*(d+1)+1)) → D → ℝ)
    (φ : List (Fin (oddReferenceDimension p m d+1) × (Fin m → ZMod p)) → ZMod p)
    (hinv : ∀σ : OrderedJoinFace (oddReferenceDimension p m d)
        (oddReferenceDimension p m d-1) (Fin m → ZMod p),
      zeroFreeOrderedFace (oddReferenceDimension p m d)
        (simplexDimensionCast (oddReferenceTotalDegree p m d hp) f) _ σ →
        ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ : OrderedJoinFace (oddReferenceDimension p m d)
        (oddReferenceDimension p m d) (Fin m → ZMod p),
      zeroFreeOrderedFace (oddReferenceDimension p m d)
        (simplexDimensionCast (oddReferenceTotalDegree p m d hp) f) _ σ →
        oddCharacterReference p m d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    (p^m)^((p^m-1)*(d+1)) ≤
      4^((p^m-1)*(d+1)) * Nat.factorial (p^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p m d) *
          tverbergPartitionCount ((p^m-1)*(d+1)) (p^m) f := by
  have h := odd_primePower_count_of_zeroFree_list_primitive p m d hp hm
    (simplexDimensionCast (oddReferenceTotalDegree p m d hp) f) φ hinv hprimitive
  rwa [tverbergPartitionCount_dimensionCast] at h

end AsymptoticSierksma
