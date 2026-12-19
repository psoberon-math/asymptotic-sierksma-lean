module
public import AsymptoticSierksma.PrimeSierksmaExact
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The constructed geometric primitive gives a genuine top-cochain primitive
on every unsuccessful closed facet in the displayed even dimension. -/
theorem exists_unsuccessful_carry_primitive_even (p k : ℕ) [Fact p.Prime]
    {D : Type*} [Fintype D]
    (hdim : 2*(k+1)=Fintype.card (Option D)*(p-1))
    (f : RealSimplex (Fin (2*(k+1)+1))→D→ℝ) (hf : Continuous f) :
    ∃v : OrderedJoinCochain (ZMod p) (ZMod p) (2*(k+1)) (2*(k+1)-1),
      ∀w : Fin (2*(k+1)+1)→ZMod p,
        (¬SuccessfulColoring (Fin (2*(k+1)+1)) (ZMod p) f w) →
        carryCupCochain p (k+1) (OrderedJoinFace.top w) =
          topCoboundary (ZMod p) (ZMod p) (2*(k+1)) (by omega) v (OrderedJoinFace.top w) := by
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
  have hi : ∀ (σ : OrderedJoinFace (2*(k+1)) (2*(k+1)-1) (ZMod p)),
      zeroFreeOrderedFace (2*(k+1)) f (2*(k+1)-1) σ →
      ∀t:ZMod p,φ (σ.translate t).vertexWord=φ σ.vertexWord := by
    intro σ hσ t
    rw [OrderedJoinFace.vertexWord_translate]
    have h := hinv (Multiplicative.ofAdd t) σ.vertexWord (by simp;omega) (hcell σ hσ)
    simpa [colorVertex_smul,add_comm] using h
  have hp : ∀ (σ : OrderedJoinFace (2*(k+1)) (2*(k+1)) (ZMod p)),
      zeroFreeOrderedFace (2*(k+1)) f (2*(k+1)) σ →
      carryCupCochain p (k+1) σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
    intro σ hσ
    change carryCupCoefficient p (k+1) σ.colors = _
    rw [←listCarryCochain_vertexWord]
    exact hprimitive σ.vertexWord σ.vertexWord_length (hcell σ hσ)
  obtain ⟨u,v,hu,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod p) (ZMod p) (2*(k+1)) (by omega) f (carryCupCochain p (k+1)) φ hi hp
  refine ⟨v,?_⟩
  intro w hw
  have hz : u (OrderedJoinFace.top w)=0 := by
    by_contra h
    exact hw (hs w h)
  have he := congrArg (fun z : OrderedJoinCochain (ZMod p) (ZMod p) (2*(k+1)) (2*(k+1))=>
    z (OrderedJoinFace.top w)) hu
  change u (OrderedJoinFace.top w) = carryCupCochain p (k+1) (OrderedJoinFace.top w) -
    topCoboundary (ZMod p) (ZMod p) (2*(k+1)) (by omega) v (OrderedJoinFace.top w) at he
  rw [hz] at he
  exact sub_eq_zero.mp he.symm

/-- The same actual primitive with the reference transported to its displayed
top dimension, using only the equality of dimensions. -/
theorem exists_unsuccessful_carryTop_primitive (p n : ℕ) [Fact p.Prime]
    (heven : 2*(n/2)=n) (hn : 0<n) {D : Type*} [Fintype D]
    (hdim : n=Fintype.card (Option D)*(p-1))
    (f : RealSimplex (Fin (n+1))→D→ℝ) (hf : Continuous f) :
    ∃v : OrderedJoinCochain (ZMod p) (ZMod p) n (n-1),
      ∀w : Fin (n+1)→ZMod p,
        (¬SuccessfulColoring (Fin (n+1)) (ZMod p) f w) →
        carryTopReference p n heven (OrderedJoinFace.top w) =
          topCoboundary (ZMod p) (ZMod p) n hn v (OrderedJoinFace.top w) := by
  obtain ⟨k,hk⟩ : ∃k,n=2*(k+1) := ⟨n/2-1,by omega⟩
  rcases hk with rfl
  have hdiv : 2*(k+1)/2=k+1 := by omega
  have href : carryTopReference p (2*(k+1)) heven = carryCupCochain p (k+1) := by
    have transport (a b : ℕ) (h : a=b) :
        cast (congrArg (fun j=>OrderedJoinCochain (ZMod p) (ZMod p) (2*j) (2*j)) h)
          (carryCupCochain p a) = carryCupCochain p b := by
      subst b
      rfl
    exact transport _ _ hdiv
  rw [href]
  exact exists_unsuccessful_carry_primitive_even p k hdim f hf

/-- The previously isolated supported-carry target is now proved for every
continuous map and odd prime; no cochain existence is assumed. -/
theorem primeSupportedCarryTarget_proved : PrimeSupportedCarryTarget := by
  intro p d inst hp
  dsimp only
  intro f hf
  apply exists_unsuccessful_carryTop_primitive p ((p-1)*(d+1))
    (prime_top_dimension_even p d hp) (Nat.mul_pos (by omega) (Nat.succ_pos d))
    (by simp [Fintype.card_option,Nat.mul_comm]) f hf

end AsymptoticSierksma
