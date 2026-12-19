module

public import AsymptoticSierksma.OddPowerGeometricPrimitive
public import AsymptoticSierksma.PrimeSierksmaExact

/-! The continuous odd prime-power theorem, joining the actual character
geometry and signed refinement primitive to the exact finite count. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The continuous character construction gives the primitive of the exact
canonical reference on every original zero-free ordered face. -/
theorem exists_zeroFree_oddCanonicalReference_primitive (a k d : ℕ)
    [Fact (2*a+1).Prime] (ha : 0<a) (hk : 0<k)
    (f : RealSimplex (Fin (oddReferenceDimension (2*a+1) k d+1))→Fin d→ℝ)
    (hf : Continuous f) :
    ∃φ:List (Fin (oddReferenceDimension (2*a+1) k d+1)×(Fin k→ZMod (2*a+1)))→ZMod (2*a+1),
      (∀σ:OrderedJoinFace (oddReferenceDimension (2*a+1) k d)
          (oddReferenceDimension (2*a+1) k d-1) (Fin k→ZMod (2*a+1)),
        zeroFreeOrderedFace (oddReferenceDimension (2*a+1) k d) f _ σ→
          ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (oddReferenceDimension (2*a+1) k d)
          (oddReferenceDimension (2*a+1) k d) (Fin k→ZMod (2*a+1)),
        zeroFreeOrderedFace (oddReferenceDimension (2*a+1) k d) f _ σ→
          oddCharacterReference (2*a+1) k d σ=
            evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  letI : NeZero k := ⟨by omega⟩
  have hN : oddReferenceDimension (2*a+1) k d=2*oddCharacterLength (2*a+1) k d :=
    sum_pairedMultiplicity (oddOrderedCharacterLead (2*a+1) k d)
  have hNpos : 0<oddReferenceDimension (2*a+1) k d := by
    rw [hN]
    exact Nat.mul_pos (by omega) (oddCharacterLength_pos (2*a+1) k d (by omega) hk)
  have hcell {q : ℕ}
      (σ : OrderedJoinFace (oddReferenceDimension (2*a+1) k d) q (Fin k→ZMod (2*a+1)))
      (hσ : zeroFreeOrderedFace (oddReferenceDimension (2*a+1) k d) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin (oddReferenceDimension (2*a+1) k d+1))
        (Fin k→ZMod (2*a+1)) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet∈zeroFreeComplex (Fin (oddReferenceDimension (2*a+1) k d+1))
      (Fin k→ZMod (2*a+1)) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_odd_reference_primitive a k d ha
    (Fin (oddReferenceDimension (2*a+1) k d+1)) f hf
  refine ⟨φ,?_,?_⟩
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord
      (by simp only [OrderedJoinFace.vertexWord_length];omega) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [oddCharacterReference_list]
    exact (hprimitive σ.vertexWord
      (by simp only [OrderedJoinFace.vertexWord_length];omega) (hcell σ hσ)).symm

/-- The continuous odd prime-power count on exactly the original manuscript
simplex and actual unordered Fin(p^k)-partitions. Continuity is the only
geometric premise. -/
theorem continuous_odd_primePower_sierksma (p k d : ℕ) [Fact p.Prime]
    (hp : 2<p) (hk : 0<k)
    (f : RealSimplex (Fin ((p^k-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    (p^k)^((p^k-1)*(d+1)) ≤
      4^((p^k-1)*(d+1)) * Nat.factorial (p^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p k d) *
          tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f := by
  obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpa : p=2*a+1 := by omega
  subst p
  let f' := simplexDimensionCast (oddReferenceTotalDegree (2*a+1) k d hp) f
  have hf' : Continuous f' :=
    continuous_simplexDimensionCast (oddReferenceTotalDegree (2*a+1) k d hp) f hf
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_oddCanonicalReference_primitive a k d
    (by omega) hk f' hf'
  exact odd_primePower_count_of_zeroFree_list_primitive_exact (2*a+1) k d hp hk f φ hinv hprimitive

end AsymptoticSierksma
