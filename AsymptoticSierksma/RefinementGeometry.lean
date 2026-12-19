module
public import AsymptoticSierksma.BarycentricRefinement
public import AsymptoticSierksma.BarycentricMesh

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
section Average
variable {V A : Type*} [Fintype A]

/-- Finite centroids stay in the ordinary original-label simplex. -/
def simplexAverage (s : Finset V) (hs : s.Nonempty) (x : V → RealSimplex A) : RealSimplex A :=
  ⟨fun a => (s.card : ℝ)⁻¹ * ∑ v ∈ s, (x v).val a, by
    constructor
    · intro a
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun v _ => (x v).property.1 a))
    · rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [fun v => (x v).property.2]
      have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
      simp [nsmul_eq_mul, hn]⟩

/-- The geometric averaging operation is exactly the normed-space average
used in the mesh contraction estimate. -/
theorem simplexAverage_eq_faceAverage (s : Finset V) (hs : s.Nonempty)
    (x : V → RealSimplex A) :
    (simplexAverage s hs x).val = faceAverage s (fun v => (x v).val) := by
  funext a
  simp [simplexAverage, faceAverage, Finset.sum_apply]

theorem simplexAverage_outside (s : Finset V) (hs : s.Nonempty) (x : V → RealSimplex A)
    (t : Finset A) (h : ∀ v ∈ s, ∀ a ∉ t, (x v).val a = 0) (a : A) (ha : a ∉ t) :
    (simplexAverage s hs x).val a = 0 := by
  change (s.card : ℝ)⁻¹ * ∑ v ∈ s, (x v).val a = 0
  rw [Finset.sum_eq_zero (fun v hv => h v hv a ha), mul_zero]
end Average

section Support
variable (I C : Type*) [Fintype I] [Fintype C]

/-- A simplex point supported on a deleted-join face is an actual point of
the deleted join. -/
def simplexOnDeletedJoinFace (x : RealSimplex (I × C)) (s : Finset (I × C))
    (hs : IsDeletedJoinFace I C s) (hx : ∀ ic ∉ s, x.val ic = 0) : DeletedJoin I C :=
  ⟨x, by
    intro i c d hcd
    by_cases hc : (i,c) ∈ s
    · by_cases hd : (i,d) ∈ s
      · exact (hcd (hs.2 i c d hc hd)).elim
      · rw [hx _ hd, mul_zero]
    · rw [hx _ hc, zero_mul]⟩

variable {V D : Type*} [Nonempty I]

/-- A centroid of finitely many points in one closed zero-free face remains
in that same actual zero-free face. This is the support invariant for all
iterated barycentric refinements. -/
def zeroFreeFaceAverage (f : RealSimplex I → D → ℝ) (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    {z : DeletedJoin I C // InZeroFreeRealization I C f z} := by
  let a := simplexAverage s hs (fun v => (x v).val.val)
  have ha : ∀ ic ∉ t, a.val ic = 0 := by
    intro ic hic
    exact simplexAverage_outside s hs _ t hx ic hic
  exact ⟨simplexOnDeletedJoinFace I C a t ht.1 ha, ⟨t,ht,ha⟩⟩

/-- The support-preserving centroid has the exact coordinates used by the
analytic barycentric contraction lemma. -/
theorem zeroFreeFaceAverage_eq_faceAverage (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    (zeroFreeFaceAverage I C f s hs x t ht hx).val.val.val =
      faceAverage s (fun v => (x v).val.val.val) :=
  simplexAverage_eq_faceAverage s hs _

/-- Closed-face support survives the actual centroid operation. -/
theorem zeroFreeFaceAverage_onFace (f : RealSimplex I → D → ℝ)
    (s : Finset V) (hs : s.Nonempty)
    (x : V → {z : DeletedJoin I C // InZeroFreeRealization I C f z})
    (t : Finset (I × C)) (ht : t ∈ zeroFreeComplex I C f)
    (hx : ∀ v ∈ s, OnDeletedJoinFace I C t (x v).val) :
    OnDeletedJoinFace I C t (zeroFreeFaceAverage I C f s hs x t ht hx).val :=
  fun ic hic => simplexAverage_outside s hs _ t hx ic hic

end Support
end AsymptoticSierksma
