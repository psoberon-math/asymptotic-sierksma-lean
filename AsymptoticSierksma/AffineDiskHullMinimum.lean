module
public import AsymptoticSierksma.AffineDiskMinimum
public import AsymptoticSierksma.AffineDiskSimplexImage
public import AsymptoticSierksma.SelectionAffineHulls
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual proper-skeleton minimum controls the entire convex hull of
any selected set of tensor vertices that omits an original position. -/
theorem affineSarkaria_hull_minimum_of_missing {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (δ : ℝ)
    (hmin : ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖)
    (pos : J ↪ I) (color : J → C) (i₀ : I) (hi₀ : i₀∉Set.range pos)
    (A : EuclideanSpace ℝ (C × Option D))
    (hA : A∈convexHull ℝ (Set.range (fun j=>affineSarkariaEuclideanVertex x (pos j) (color j)))) :
    δ≤‖A‖ := by
  rw [←Set.image_univ] at hA
  obtain ⟨weight,_,heq⟩ := (affine_face_hull_iff _ _ _).mp hA
  have hz : affineDiskSimplexImage pos color weight∈affineProperSkeleton I C :=
    ⟨i₀,fun c=>affineDiskSimplexImage_unused pos color weight i₀ hi₀ c⟩
  have h := hmin (affineDiskSimplexImage pos color weight) hz
  rw [affineDiskSimplexImage_section] at h
  exact heq ▸ h

/-- In particular the same minimum holds on every selected simplex of
strictly smaller dimension than the original deleted join. -/
theorem affineSarkaria_hull_minimum_of_card_lt {J I C D : Type*}
    [Fintype J] [Fintype I] [Fintype C] [Fintype D]
    (x : I → D → ℝ) (δ : ℝ)
    (hmin : ∀z∈affineProperSkeleton I C,δ≤‖affineSarkariaEuclideanMap x z‖)
    (pos : J ↪ I) (color : J → C) (hcard : Fintype.card J<Fintype.card I)
    (A : EuclideanSpace ℝ (C × Option D))
    (hA : A∈convexHull ℝ (Set.range (fun j=>affineSarkariaEuclideanVertex x (pos j) (color j)))) :
    δ≤‖A‖ := by
  have hn : ¬Function.Surjective pos := by
    intro h
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective pos h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact affineSarkaria_hull_minimum_of_missing x δ hmin pos color i hi A hA

end AsymptoticSierksma
