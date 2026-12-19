module
public import AsymptoticSierksma.BinaryPowerGeometricPrimitive
public import AsymptoticSierksma.BinaryPrimePowerCountFromPrimitive
public import AsymptoticSierksma.PrimeSierksmaExact
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reindexing only a displayed length leaves the ordered cup family unchanged. -/
theorem uniformListCup_cast_index {F V : Type*} [Field F] (e : ℕ) {a b : ℕ}
    (h : a=b) (u : Fin b→TupleCochain F V (e+1)) :
    uniformListCup e a (fun j=>u (j.cast h))=uniformListCup e b u := by
  subst b
  rfl

/-- Actual continuous binary-character geometry produces the primitive of
our canonical original reference on every zero-free ordered face. -/
theorem exists_zeroFree_binaryCanonicalReference_primitive (k d : ℕ) (hk : 0<k)
    (f : RealSimplex (Fin (binaryReferenceDimension k d+1))→Fin d→ℝ) (hf : Continuous f) :
    ∃φ:List (Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2))→ZMod 2,
      (∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d-1) (Fin k→ZMod 2),
        zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
          ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (binaryReferenceDimension k d) (binaryReferenceDimension k d) (Fin k→ZMod 2),
        zeroFreeOrderedFace (binaryReferenceDimension k d) f _ σ→
          binaryCanonicalReference k d σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  letI : NeZero k := ⟨by omega⟩
  let n := binaryCharacterLength k d-1
  have hL : n+1=binaryCharacterLength k d := by
    have := binaryCharacterLength_pos k d hk
    dsimp [n]
    omega
  have hN : binaryReferenceDimension k d=binaryCharacterLength k d :=
    binaryCharacter_total_degree _ _ _ (binaryCanonicalOrder k d)
  let e : Fin (n+1)≃Option (Fin d)×CharacterIndex 2 k 1 :=
    (finCongr hL).trans (binaryCharacterOptionOrder k d)
  have hcell {q : ℕ} (σ : OrderedJoinFace (binaryReferenceDimension k d) q (Fin k→ZMod 2))
      (hσ : zeroFreeOrderedFace (binaryReferenceDimension k d) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin (binaryReferenceDimension k d+1)) (Fin k→ZMod 2) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet∈zeroFreeComplex (Fin (binaryReferenceDimension k d+1)) (Fin k→ZMod 2) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_binary_character_list_primitive k
    (Fin (binaryReferenceDimension k d+1)) (Fin d) n e f hf
  refine ⟨φ,?_,?_⟩
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord (by simp only [OrderedJoinFace.vertexWord_length];omega)
      (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [binaryCanonicalReference_list]
    have h := hprimitive σ.vertexWord (by simp only [OrderedJoinFace.vertexWord_length];omega) (hcell σ hσ)
    rw [h]
    symm
    change uniformListCup 0 (n+1)
      (fun j=>signTupleEdge (fun v : Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2)=>
        ∑i,binaryOrderedCharacterVector k d (j.cast hL) i*v.2 i)) σ.vertexWord = _
    exact congrFun (uniformListCup_cast_index 0 hL
      (fun a=>signTupleEdge (fun v : Fin (binaryReferenceDimension k d+1)×(Fin k→ZMod 2)=>
        ∑i,binaryOrderedCharacterVector k d a i*v.2 i))) σ.vertexWord

/-- The continuous binary prime-power theorem on exactly the original
simplex labels and actual unordered Fin(2^k)-partitions, with no cohomology,
support, geometric primitive, or reference-identity assumptions. -/
theorem continuous_binary_primePower_sierksma (k d : ℕ) (hk : 0<k)
    (f : RealSimplex (Fin ((2^k-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    (2^k)^((2^k-1)*(d+1)) ≤
      4^((2^k-1)*(d+1)) * Nat.factorial (2^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 k d) *
          tverbergPartitionCount ((2^k-1)*(d+1)) (2^k) f := by
  let f' := simplexDimensionCast (binaryReferenceTotalDegree k d) f
  have hf' : Continuous f' := continuous_simplexDimensionCast (binaryReferenceTotalDegree k d) f hf
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_binaryCanonicalReference_primitive k d hk f' hf'
  exact binary_primePower_count_of_zeroFree_list_primitive_exact k d hk f φ hinv hprimitive

end AsymptoticSierksma
