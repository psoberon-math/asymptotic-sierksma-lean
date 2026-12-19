module
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic

/-!
# Barycentric contraction

The exact nested-face estimate is proved by cancelling the smaller-face
sum. It applies to arbitrary indexed points in a real normed space and
then bounds the diameter of every chain simplex by `N/(N+1)` times the
original diameter. No affine independence is needed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary average of a finite indexed family of points. -/
def faceAverage (s : Finset ι) (v : ι → E) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, v i

lemma card_smul_faceAverage (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    (s.card : ℝ) • faceAverage s v = ∑ i ∈ s, v i := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [faceAverage, smul_smul, hn]

lemma faceAverage_sub (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (x : E) :
    faceAverage s v-x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, (v i-x) := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rfl

/-- Averaging points within distance `D` of `x` remains within that distance. -/
theorem faceAverage_dist_le (s : Finset ι) (hs : s.Nonempty) (v : ι → E)
    (x : E) (D : ℝ) (hD : ∀ i ∈ s, dist (v i) x ≤ D) :
    dist (faceAverage s v) x ≤ D := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [dist_eq_norm,faceAverage_sub s hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i-x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      exact Finset.sum_le_sum (fun i hi => by simpa only [dist_eq_norm] using hD i hi)
    _ = D := by simp [hn.ne']


lemma faceAverage_eq_centroid (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    faceAverage s v=s.centroid ℝ v := by
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [faceAverage,Finset.centroidWeights,Finset.smul_sum]

lemma sum_sub_faceAverage (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    (∑ i ∈ s, (v i-faceAverage s v))=0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,
    card_smul_faceAverage s hs,sub_self]

/-- Cancellation of the entire smaller face isolates the strict complement. -/
lemma faceAverage_sub_faceAverage [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    faceAverage B v-faceAverage A v =
      (B.card : ℝ)⁻¹ • ∑ i ∈ B\A, (v i-faceAverage A v) := by
  rw [faceAverage_sub B (hA.mono hAB)]
  congr 1
  rw [←Finset.sum_sdiff hAB, sum_sub_faceAverage A hA,add_zero]


/-- Exact contraction for centroids of nested nonempty faces. -/
theorem faceAverage_nested_dist_le [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (D : ℝ)
    (hdiam : ∀ i ∈ B, ∀ j ∈ B, dist (v i) (v j)≤D) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*D := by
  have hB : B.Nonempty := hA.mono hAB
  have hb : 0<(B.card:ℝ) := by exact_mod_cast hB.card_pos
  rw [dist_comm, dist_eq_norm, faceAverage_sub_faceAverage A B hA hAB,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le)]
  calc
    _ ≤ (B.card:ℝ)⁻¹ * ∑ i ∈ B\A, ‖v i-faceAverage A v‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hb.le)
    _ ≤ (B.card:ℝ)⁻¹ * ∑ _i ∈ B\A, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      apply Finset.sum_le_sum
      intro i hi
      have hbmem := (Finset.mem_sdiff.mp hi).1
      have hd := faceAverage_dist_le A hA v (v i) D
        (fun j hj => hdiam j (hAB hj) i hbmem)
      simpa only [dist_comm,dist_eq_norm] using hd
    _ = (1-(A.card:ℝ)/(B.card:ℝ))*D := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hAB,
        Nat.cast_sub (Finset.card_le_card hAB)]
      field_simp

/-- The dimension-only contraction factor is `N/(N+1)`. -/
theorem faceAverage_nested_dist_le_dimension [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (N : ℕ)
    (hcard : B.card≤N+1) (D : ℝ) (hD : 0≤D)
    (hdiam : ∀ i ∈ B, ∀ j ∈ B, dist (v i) (v j)≤D) :
    dist (faceAverage A v) (faceAverage B v) ≤ (N:ℝ)/(N+1)*D := by
  apply (faceAverage_nested_dist_le A B hA hAB v D hdiam).trans
  apply mul_le_mul_of_nonneg_right _ hD
  have ha : 1≤(A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hb : 0<(B.card:ℝ) := by exact_mod_cast (hA.mono hAB).card_pos
  have hc : (B.card:ℝ)≤(N:ℝ)+1 := by exact_mod_cast hcard
  have hn : 0<(N:ℝ)+1 := by positivity
  have hd : 1/((N:ℝ)+1) ≤ (A.card:ℝ)/(B.card:ℝ) := by
    apply (div_le_div_iff₀ hn hb).mpr
    nlinarith
  have he : 1-1/((N:ℝ)+1)=(N:ℝ)/(N+1) := by field_simp; ring
  linarith

/-- Diameter specialization for a finite set of original points. -/
theorem faceAverage_nested_diam [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*Metric.diam (v '' (B : Set ι)) := by
  apply faceAverage_nested_dist_le A B hA hAB v
  intro i hi j hj
  exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
    ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩

/-- The usual barycentric mesh constant, for indexed original points. -/
theorem faceAverage_nested_diam_dimension [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (N : ℕ) (hcard : B.card≤N+1) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (N:ℝ)/(N+1)*Metric.diam (v '' (B : Set ι)) := by
  apply faceAverage_nested_dist_le_dimension A B hA hAB v N hcard _ Metric.diam_nonneg
  intro i hi j hj
  exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
    ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩


/-- Every chain of nonempty faces yields a barycentric simplex whose
vertex diameter contracts by the usual dimension factor. -/
theorem faceAverage_chain_diam_le [DecidableEq ι]
    (C : Finset (Finset ι)) (B : Finset ι) (v : ι → E) (N : ℕ)
    (hne : ∀ s ∈ C, s.Nonempty) (hsub : ∀ s ∈ C, s⊆B)
    (hchain : ∀ s ∈ C, ∀ t ∈ C, s⊆t ∨ t⊆s) (hcard : B.card≤N+1) :
    Metric.diam ((fun s => faceAverage s v) '' (C : Set (Finset ι))) ≤
      (N:ℝ)/(N+1)*Metric.diam (v '' (B : Set ι)) := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have hdiam : ∀ i ∈ B, ∀ j ∈ B,
      dist (v i) (v j)≤Metric.diam (v '' (B:Set ι)) := by
    intro i hi j hj
    exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
      ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  rcases hchain s hs t ht with hst | hts
  · exact faceAverage_nested_dist_le_dimension s t (hne s hs) hst v N
      ((Finset.card_le_card (hsub t ht)).trans hcard) _ Metric.diam_nonneg
      (fun i hi j hj => hdiam i (hsub t ht hi) j (hsub t ht hj))
  · rw [dist_comm]
    exact faceAverage_nested_dist_le_dimension t s (hne t ht) hts v N
      ((Finset.card_le_card (hsub s hs)).trans hcard) _ Metric.diam_nonneg
      (fun i hi j hj => hdiam i (hsub s hs hi) j (hsub s hs hj))

/-- Mathlib centroid form of the exact nested-face contraction. -/
theorem centroid_nested_dist_le [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    dist (A.centroid ℝ v) (B.centroid ℝ v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*Metric.diam (v '' (B : Set ι)) := by
  rw [←faceAverage_eq_centroid A hA,←faceAverage_eq_centroid B (hA.mono hAB)]
  exact faceAverage_nested_diam A B hA hAB v

end AsymptoticSierksma
