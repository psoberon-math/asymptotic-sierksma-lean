module
public import AsymptoticSierksma.BinaryGeometricPrimitive
public import AsymptoticSierksma.SingleSupportedBinary
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The homogeneous list sign cup restricts to exactly the previously
certified sign cup coefficient on genuine ordered faces. -/
theorem listSignCochain_vertexWord {N b : ℕ} (σ : OrderedJoinFace N b (ZMod 2)) :
    listSignCochain b (Prod.snd : Fin (N+1)×ZMod 2→ZMod 2) σ.vertexWord=
      signCupCoefficient b σ.colors := by
  simp only [listSignCochain,OrderedJoinFace.vertexWord,tupleListCochain_ofFn]

/-- The full continuous binary endpoint: an actual unordered two-block
partition exists on the unchanged original simplex labels in every dimension.
Continuity is the only hypothesis on the map. -/
theorem continuous_binary_sierksma (d : ℕ)
    (f : RealSimplex (Fin ((d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    1≤tverbergPartitionCount (d+1) 2 f := by
  classical
  have hcell {q : ℕ} (σ : OrderedJoinFace (d+1) q (ZMod 2))
      (hσ : zeroFreeOrderedFace (d+1) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin ((d+1)+1)) (ZMod 2) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet∈zeroFreeComplex (Fin ((d+1)+1)) (ZMod 2) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_binary_list_primitive
    (Fin ((d+1)+1)) (Fin d) d (by simp) f hf
  apply binary_count_of_zeroFree_list_primitive (d+1) (Nat.succ_pos d) f φ
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord (by simp) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [← listSignCochain_vertexWord]
    exact hprimitive σ.vertexWord σ.vertexWord_length (hcell σ hσ)

/-- The same endpoint in the common denominator-cleared prime scale. -/
theorem continuous_binary_sierksma_uniform (d : ℕ)
    (f : RealSimplex (Fin ((d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    2^(d+1)≤4^(d+1)*Nat.factorial (2-1)*tverbergPartitionCount (d+1) 2 f := by
  have h := continuous_binary_sierksma d f hf
  have hp : 2^(d+1)≤4^(d+1) := Nat.pow_le_pow_left (by decide) _
  simpa using hp.trans (Nat.le_mul_of_pos_right _ h)

end AsymptoticSierksma
