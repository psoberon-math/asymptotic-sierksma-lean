module
public import AsymptoticSierksma.BinaryCharacterList
public import AsymptoticSierksma.PrimeCountFromPrimitive
public import AsymptoticSierksma.CountSpecialization
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The binary finite count follows from only an invariant geometric list
primitive of the explicit full-character reference on actual zero-free faces. -/
theorem binary_primePower_count_of_zeroFree_list_primitive_strong (k d : ℕ) (hk : 0<k)
    {D : Type*} (f : RealSimplex (Fin (binaryReferenceDimension k d+1))→D→ℝ)
    (φ : List (Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2))→ZMod 2)
    (hinv : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d-1) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
        ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
        binaryCanonicalReference k d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    (2^k)^((2^k-1)*(d+1)) ≤
      2^((2^k-1)*(d+1)) * Nat.factorial (2^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 k d) *
          tverbergPartitionCount (binaryReferenceDimension k d) (2^k) f := by
  have hN : 0<binaryReferenceDimension k d := by
    change 0<∑i,manuscriptDegrees 2 k d i
    rw [binaryCharacter_total_degree _ _ _ (binaryCanonicalOrder k d)]
    exact binaryCharacterLength_pos k d hk
  obtain ⟨A,v,hA,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive (ZMod 2) (Fin k→ZMod 2)
    _ hN f (binaryCanonicalReference k d) φ hinv hprimitive
  have h := binary_staircase_count_from_character_reference (binaryCharacterLength k d) k d
    (binaryCanonicalOrder k d) (binaryCharacterLength_pos k d hk) f A hs (-v) (by
      rw [map_neg,←sub_eq_add_neg]
      exact hA)
  rw [primePower_partition_count_eq] at h
  change (2^k)^(binaryReferenceDimension k d) ≤
    2^(binaryReferenceDimension k d)*Nat.multinomial Finset.univ (manuscriptDegrees 2 k d)*
      Nat.factorial (2^k-1)*tverbergPartitionCount (binaryReferenceDimension k d) (2^k) f at h
  calc
    _ = (2^k)^(binaryReferenceDimension k d) := congrArg _ (binaryReferenceTotalDegree k d).symm
    _ ≤ _ := h
    _ = _ := by
      rw [show 2^(binaryReferenceDimension k d)=2^((2^k-1)*(d+1)) from
        congrArg (fun n=>2^n) (binaryReferenceTotalDegree k d)]
      ring

/-- The uniform denominator used in the stated prime-power bound. The
binary argument in fact provides the stronger denominator 2^N above. -/
theorem binary_primePower_count_of_zeroFree_list_primitive (k d : ℕ) (hk : 0<k)
    {D : Type*} (f : RealSimplex (Fin (binaryReferenceDimension k d+1))→D→ℝ)
    (φ : List (Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2))→ZMod 2)
    (hinv : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d-1) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
        ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
        binaryCanonicalReference k d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    (2^k)^((2^k-1)*(d+1)) ≤
      4^((2^k-1)*(d+1)) * Nat.factorial (2^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 k d) *
          tverbergPartitionCount (binaryReferenceDimension k d) (2^k) f := by
  apply (binary_primePower_count_of_zeroFree_list_primitive_strong k d hk f φ hinv hprimitive).trans
  gcongr
  norm_num

/-- The exact original simplex and actual unordered Fin(2^k)-partition count;
all dimension and color relabeling transports have been discharged. -/
theorem binary_primePower_count_of_zeroFree_list_primitive_exact (k d : ℕ) (hk : 0<k)
    {D : Type*} (f : RealSimplex (Fin ((2^k-1)*(d+1)+1))→D→ℝ)
    (φ : List (Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2))→ZMod 2)
    (hinv : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d-1) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d)
        (simplexDimensionCast (binaryReferenceTotalDegree k d) f) _ σ→
        ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d) (Fin k→ZMod 2),
      zeroFreeOrderedFace (binaryReferenceDimension k d)
        (simplexDimensionCast (binaryReferenceTotalDegree k d) f) _ σ→
        binaryCanonicalReference k d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    (2^k)^((2^k-1)*(d+1)) ≤
      4^((2^k-1)*(d+1)) * Nat.factorial (2^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 k d) *
          tverbergPartitionCount ((2^k-1)*(d+1)) (2^k) f := by
  have h := binary_primePower_count_of_zeroFree_list_primitive k d hk
    (simplexDimensionCast (binaryReferenceTotalDegree k d) f) φ hinv hprimitive
  rwa [tverbergPartitionCount_dimensionCast] at h

end AsymptoticSierksma
