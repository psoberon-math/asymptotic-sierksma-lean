module
public import AsymptoticSierksma.AffineMovingCharacters
public import AsymptoticSierksma.AffineDiskFixedGeometry
public import AsymptoticSierksma.AffineDiskAssembly
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Number of moving character planes in the critical cyclic restriction. -/
def affineDiskMovingFactors (a d : ℕ) : ℕ := (d+1)*a

/-- Literal fixed-space dimension, in the cube coordinate order. -/
def affineDiskFixedFactors (a r d : ℕ) : ℕ := (r-(2*a+1))*(d+1)

theorem affineDiskMovingFactors_pos (a d : ℕ) (ha : 0<a) :
    0<affineDiskMovingFactors a d := Nat.mul_pos (by omega) ha

theorem affineDiskFixedFactors_pos (a r d : ℕ) (hr : 2*a+1<r) :
    0<affineDiskFixedFactors a r d := Nat.mul_pos (by omega) (by omega)

theorem affineDisk_moving_dimension (a d : ℕ) :
    ((2*a+1)-1)*(d+1)=2*affineDiskMovingFactors a d := by
  simp [affineDiskMovingFactors]
  ring

theorem affineDisk_critical_dimension (a r d : ℕ) (hr : 2*a+1≤r) :
    2*affineDiskMovingFactors a d+affineDiskFixedFactors a r d=(r-1)*(d+1) := by
  have h : 2*a+(r-(2*a+1))=r-1 := by omega
  unfold affineDiskMovingFactors affineDiskFixedFactors
  calc
    2*((d+1)*a)+(r-(2*a+1))*(d+1)=(2*a+(r-(2*a+1)))*(d+1) := by ring
    _=(r-1)*(d+1) := by rw [h]

/-- The predecessor parameters expected by the positive-factor mixed cup API
have exactly the critical total degree. -/
theorem affineDisk_mixed_dimension (a r d : ℕ) (ha : 0<a) (hr : 2*a+1<r) :
    (2*(affineDiskMovingFactors a d-1)+2)+(affineDiskFixedFactors a r d-1+1)=
      (r-1)*(d+1) := by
  have hM := affineDiskMovingFactors_pos a d ha
  have hq := affineDiskFixedFactors_pos a r d hr
  have h := affineDisk_critical_dimension a r d (le_of_lt hr)
  omega

/-- The one fixed order of moving chart factors used both by geometry and
by the scalar normalization of the raw carry cup. -/
def affineDiskMovingOrder (a d : ℕ) [Fact (2*a+1).Prime] :
    Fin (affineDiskMovingFactors a d) ≃ Option (Fin d) × CharacterIndex (2*a+1) 1 a :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_congr (cyclicCharacterIndexEquiv (2*a+1) a)]
    simp [affineDiskMovingFactors])).symm

/-- Fixed chart factors use exactly the existing literal fixed-entry order. -/
def affineDiskFixedOrder (a r d : ℕ) :
    Fin (affineDiskFixedFactors a r d) ≃ Option (Fin d) × Fin (r-(2*a+1)) :=
  (affineDiskFixedIndex (2*a+1) r d).symm.trans (Equiv.prodComm _ _)

@[simp] theorem affineDiskFixedOrder_entry (a r d : ℕ) [Fact (2*a+1).Prime]
    (v : Fin (affineDiskFixedFactors a r d) → ℝ) (i : Fin (affineDiskFixedFactors a r d)) :
    (affineDiskFixedCoordinates (2*a+1) r d v).val
      (Sum.inr (affineDiskFixedOrder a r d i).2,(affineDiskFixedOrder a r d i).1)=v i := by
  change v (affineDiskFixedIndex (2*a+1) r d ((affineDiskFixedIndex (2*a+1) r d).symm i))=v i
  exact congrArg v ((affineDiskFixedIndex (2*a+1) r d).apply_symm_apply i)

/-- Exact relative primitive interface in the natural grid dimension. -/
def AffineDiskGridBadPrimitive (r p d M q : ℕ) [Fact p.Prime]
    (x : Fin (2*M+q+1) → Fin d → ℝ) : Prop :=
  ∀t : Fin (2*M+q+1) → ZMod p,
    ∃φ : List (Fin (2*M+1) × ZMod p) → ZMod p,
      (∀σ : OrderedJoinFace (2*M) (2*M-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ : OrderedJoinFace (2*M) (2*M) (ZMod p),
        affineDiskBadFace (r:=r) d (affineSimplexMap x) t (2*M) σ →
        carryCupCochain p M σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)

/-- The natural grid-dimensional interface specializes to the exact critical
count. The zero-dimensional disk uses the certified prime theorem; generic
proper-skeleton hypotheses are discharged by the dense perturbation wrapper. -/
theorem affineDisk_count_of_grid_bad_primitives (a r d : ℕ)
    [Fact (2*a+1).Prime] [NeZero r] (ha : 0<a) (hpr : 2*a+1≤r)
    (hrelative : 2*a+1<r →
      ∀x : Fin (2*affineDiskMovingFactors a d+affineDiskFixedFactors a r d+1)→Fin d→ℝ,
        (∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w→ColoringBlocksBounded (d+1) w)→
        (∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0)→
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
        AffineDiskGridBadPrimitive r (2*a+1) d (affineDiskMovingFactors a d)
          (affineDiskFixedFactors a r d) x)
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
      r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affineDisk_count_of_generic_bad_primitives r (2*a+1) d (affineDiskMovingFactors a d)
    (by omega) hpr (affineDiskMovingFactors_pos a d ha) (affineDisk_moving_dimension a d)
  intro hr
  have hdim := affineDisk_critical_dimension a r d hpr
  have h := hrelative hr
  unfold AffineDiskGridBadPrimitive at h
  rw [hdim] at h
  exact h

end AsymptoticSierksma
