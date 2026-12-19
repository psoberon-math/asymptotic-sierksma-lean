module
public import AsymptoticSierksma.PrimeGeometricPrimitive
public import AsymptoticSierksma.PrimeCountFromPrimitive

/-! The continuous prime-case count, using the constructed zero-free primitive. -/
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- End-to-end bound in an explicitly even top dimension. No supported
representative or cohomology hypothesis is assumed. -/
theorem continuous_prime_count_even (p k : ℕ) [Fact p.Prime] (hp : 2<p)
    {D : Type*} [Fintype D]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex (Fin (2*(k+1)+1)) → D → ℝ) (hf : Continuous f) :
    p^(2*(k+1)) ≤ 4^(2*(k+1)) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*(k+1)+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*(k+1)+1)) (ZMod p) f)).card) := by
  classical
  have hcell {q : ℕ} (σ : OrderedJoinFace (2*(k+1)) q (ZMod p))
      (hσ : zeroFreeOrderedFace (2*(k+1)) f q σ) :
      IsOrderedComplexWord (zeroFreeComplex (Fin (2*(k+1)+1)) (ZMod p) f) σ.vertexWord := by
    refine ⟨σ.vertexWord_nodup,Or.inr ?_⟩
    change σ.vertexSet ∈ zeroFreeComplex (Fin (2*(k+1)+1)) (ZMod p) f at hσ
    convert hσ using 1
    ext v
    simp [OrderedJoinFace.vertexSet]
  obtain ⟨φ,hinv,hprimitive⟩ := exists_zeroFree_list_carry_primitive
    (Fin (2*(k+1)+1)) D p k hdim f hf
  apply prime_count_of_zeroFree_list_primitive p (k+1) hp (by omega) f φ
  · intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have hi := hinv (Multiplicative.ofAdd t) σ.vertexWord
      (by simp; omega) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using hi
  · intro σ hσ
    rw [←listCarryCochain_vertexWord]
    exact hprimitive σ.vertexWord σ.vertexWord_length (hcell σ hσ)

end AsymptoticSierksma
