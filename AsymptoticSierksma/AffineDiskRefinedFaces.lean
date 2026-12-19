module
public import AsymptoticSierksma.IteratedRelativeCarrier
public import AsymptoticSierksma.AffineDiskFixedLabels
public import Mathlib.Analysis.Normed.Module.Normalize
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual centroid remains in each affine coordinate hyperplane
containing all the vertices of its nonempty carrier. -/
theorem faceAverage_linear_coordinate {V : Type*} (s : Finset V) (hs : s.Nonempty)
    (x : V→E) (ℓ : E→ₗ[ℝ]ℝ) (value : ℝ) (hx : ∀v∈s,ℓ (x v)=value) :
    ℓ (faceAverage s x)=value := by
  rw [faceAverage,map_smul,map_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hx,Finset.sum_const,nsmul_eq_mul]
  have hn : (s.card:ℝ)≠0 := by exact_mod_cast hs.card_ne_zero
  field_simp

/-- The literal original coordinate value is retained through arbitrarily
many genuine centroid subdivisions of a specified side. -/
theorem iteratedSideCarrier_linear_coordinate {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (value : ℝ) (hB : ∀v∈B,ℓ (K.geometry.point v)=value)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ ((K.iterate r).geometry.point v)=value := by
  induction r with
  | zero => exact hB v hv
  | succ r ih =>
    apply faceAverage_linear_coordinate v.val
      (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    intro w hw
    exact ih w (hv w hw)

/-- Radial normalization of an outer face gives a strictly positive inward
scale with the precise sign required by the fixed-target chart. -/
theorem linear_coordinate_inward_normalize (ℓ : E→ₗ[ℝ]ℝ) (s : Bool) (y : E)
    (hy : ℓ y=if s then 1 else -1) :
    ∃κ:ℝ,0<κ ∧ ℓ (-NormedSpace.normalize y)=if s then -κ else κ := by
  have hy0 : y≠0 := by
    intro h
    rw [h,map_zero] at hy
    cases s <;> norm_num at hy
  refine ⟨‖y‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr hy0),?_⟩
  rw [map_neg,NormedSpace.normalize,map_smul,hy]
  cases s <;> simp

/-- Every refined vertex on the specified original side has the same
literal inward sign. Thus target signs agree with the reference side label
after any required geometric refinement. -/
theorem iteratedSideCarrier_inward_coordinate {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (s : Bool)
    (hB : ∀v∈B,ℓ (K.geometry.point v)=if s then 1 else -1)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ∃κ:ℝ,0<κ ∧ ℓ (-NormedSpace.normalize ((K.iterate r).geometry.point v))=
      if s then -κ else κ :=
  linear_coordinate_inward_normalize ℓ s _
    (iteratedSideCarrier_linear_coordinate K B ℓ _ hB r v hv)

/-- A strict sign is preserved by a nonempty genuine centroid, even when
the magnitudes of the coordinates vary arbitrarily among its vertices. -/
theorem faceAverage_linear_pos {V : Type*} (s : Finset V) (hs : s.Nonempty)
    (x : V→E) (ℓ : E→ₗ[ℝ]ℝ) (hx : ∀v∈s,0<ℓ (x v)) :
    0<ℓ (faceAverage s x) := by
  rw [faceAverage,map_smul,map_sum]
  simp only [smul_eq_mul]
  apply mul_pos
  · apply inv_pos.mpr
    exact_mod_cast hs.card_pos
  · exact Finset.sum_pos hx hs

/-- Strict coordinate positivity persists through every actual refinement;
no uniform lower bound or normalization of the refined point is required. -/
theorem iteratedSideCarrier_linear_pos {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,0<ℓ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    0<ℓ ((K.iterate r).geometry.point v) := by
  induction r with
  | zero => exact hB v hv
  | succ r ih =>
    apply faceAverage_linear_pos v.val
      (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    intro w hw
    exact ih w (hv w hw)

theorem iteratedSideCarrier_linear_neg {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,ℓ (K.geometry.point v)<0)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ ((K.iterate r).geometry.point v)<0 := by
  have h := iteratedSideCarrier_linear_pos K B (-ℓ)
    (fun w hw=>by simpa using neg_pos.mpr (hB w hw)) r v hv
  simpa using h

/-- Exact fixed-chart side signs survive all refinements of the target
section values themselves, without a second radial normalization. -/
theorem iteratedSideCarrier_linear_sign {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (s : Bool)
    (hB : ∀v∈B,if s then ℓ (K.geometry.point v)<0 else 0<ℓ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    if s then ℓ ((K.iterate r).geometry.point v)<0 else 0<ℓ ((K.iterate r).geometry.point v) := by
  cases s
  · exact iteratedSideCarrier_linear_pos K B ℓ hB r v hv
  · exact iteratedSideCarrier_linear_neg K B ℓ hB r v hv

/-- Equality of any two moving entries survives all centroid refinements,
so a side lying in the fixed subspace remains there at every stage. -/
theorem iteratedSideCarrier_linear_eq {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ₁ ℓ₂ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,ℓ₁ (K.geometry.point v)=ℓ₂ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ₁ ((K.iterate r).geometry.point v)=ℓ₂ ((K.iterate r).geometry.point v) := by
  have h := iteratedSideCarrier_linear_coordinate K B (ℓ₁-ℓ₂) 0
    (fun w hw=>by simp [hB w hw]) r v hv
  simpa only [LinearMap.sub_apply,sub_eq_zero] using h

end AsymptoticSierksma
