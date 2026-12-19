module
public import AsymptoticSierksma.AffineDiskCube
public import AsymptoticSierksma.AffineDiskDimensions
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same concrete cube boundary placed in any linearly identified fixed space. -/
def embeddedCubeBoundaryGeometry {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    FiniteGeometricComplex E where
  Vertex := Finset (Fin q)
  finiteVertex := inferInstance
  complex := cubeBoundaryComplex q
  point := fun v => e (cubeCorner q v)

/-- Linear embedding sends the entire closed boundary realization to its actual image. -/
theorem embeddedCubeBoundary_carrier {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    finiteGeometricCarrier (embeddedCubeBoundaryGeometry e) =
      e '' finiteGeometricCarrier (cubeBoundaryGeometry q) := by
  change (⋃t : {t : Finset (Finset (Fin q)) //t∈cubeBoundaryComplex q},
    convexHull ℝ ((fun v=>e (cubeCorner q v)) '' (t.val : Set (Finset (Fin q))))) =
      e.toLinearMap '' (⋃t : {t : Finset (Finset (Fin q)) //t∈cubeBoundaryComplex q},
        convexHull ℝ (cubeCorner q '' (t.val : Set (Finset (Fin q)))))
  rw [Set.image_iUnion]
  congr 1
  funext t
  rw [e.toLinearMap.image_convexHull,Set.image_image]
  rfl

theorem embeddedCubeBoundary_avoids_zero {q : ℕ} (e : (Fin q→ℝ) ≃ₗ[ℝ] E) :
    ∀y∈finiteGeometricCarrier (embeddedCubeBoundaryGeometry e),y≠0 := by
  intro y hy
  rw [embeddedCubeBoundary_carrier] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact fun h => cubeBoundaryGeometry_avoids_zero q z hz (e.injective (by simpa using h))

/-- A genuine finite centroid mesh in the actual Euclidean fixed subspace,
measured after radial normalization in that subspace's inherited norm. -/
theorem exists_embeddedCubeBoundary_radial_fine {q : ℕ}
    (e : (Fin q→ℝ) ≃ₗ[ℝ] E) (ε : ℝ) (hε : 0<ε) :
    ∃r,∀s∈((embeddedCubeBoundaryGeometry e).iterate r).complex,∀y∈convexHull ℝ
      (((embeddedCubeBoundaryGeometry e).iterate r).point ''
        (s : Set ((embeddedCubeBoundaryGeometry e).iterate r).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((embeddedCubeBoundaryGeometry e).iterate r).point v))<ε := by
  let K := embeddedCubeBoundaryGeometry e
  let D := Metric.diam (Set.range K.point)
  apply exists_iterate_radial_fine K q D Metric.diam_nonneg
    (fun s hs => (cubeBoundary_card_le q s hs).trans (by omega))
  · intro s hs
    exact Metric.diam_mono (Set.image_subset_range _ _) (Set.finite_range K.point).isBounded
  · exact embeddedCubeBoundary_avoids_zero e
  · exact hε

/-- The cube coordinates enumerate actual fixed-color/block entries. -/
def affineDiskFixedIndex (p r d : ℕ) :
    (Fin (r-p) × Option (Fin d)) ≃ Fin ((r-p)*(d+1)) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Reindex ordinary cube coordinates as literal fixed-color entries. -/
def affineDiskFixedEntryCoordinates (p r d : ℕ) :
    (Fin ((r-p)*(d+1)) → ℝ) ≃ₗ[ℝ] (Fin (r-p) → Option (Fin d) → ℝ) where
  toFun h f j := h (affineDiskFixedIndex p r d (f,j))
  invFun h i := h ((affineDiskFixedIndex p r d).symm i).1
    ((affineDiskFixedIndex p r d).symm i).2
  left_inv h := by funext i; simp
  right_inv h := by funext f j; simp
  map_add' h g := rfl
  map_smul' a h := rfl

/-- Coordinates on the actual fixed subspace, aligned with its fixed-color
entries. This alignment makes cube-side labels agree with inward sign charts. -/
def affineDiskFixedCoordinates (p r d : ℕ) [NeZero p] :
    (Fin ((r-p)*(d+1))→ℝ) ≃ₗ[ℝ]
      affineEuclideanFixedSpace (ZMod p) (Fin (r-p)) (Option (Fin d)) :=
  (affineDiskFixedEntryCoordinates p r d).trans
    (affineEuclideanFixedEquiv (ZMod p) (Fin (r-p)) (Option (Fin d))).symm

@[simp] theorem affineDiskFixedCoordinates_entry (p r d : ℕ) [NeZero p]
    (x : Fin ((r-p)*(d+1)) → ℝ) (f : Fin (r-p)) (j : Option (Fin d)) :
    (affineDiskFixedCoordinates p r d x).val (Sum.inr f,j) =
      x (affineDiskFixedIndex p r d (f,j)) := rfl

/-- The finite cube boundary used in the actual affine fixed space. -/
def affineDiskFixedBoundary (p r d : ℕ) [NeZero p] :=
  embeddedCubeBoundaryGeometry (affineDiskFixedCoordinates p r d)

theorem exists_affineDiskFixedBoundary_radial_fine (p r d : ℕ) [NeZero p]
    (ε : ℝ) (hε : 0<ε) :
    ∃a,∀s∈((affineDiskFixedBoundary p r d).iterate a).complex,∀y∈convexHull ℝ
      (((affineDiskFixedBoundary p r d).iterate a).point ''
        (s : Set ((affineDiskFixedBoundary p r d).iterate a).Vertex)),∀v∈s,
      dist (NormedSpace.normalize y)
        (NormedSpace.normalize (((affineDiskFixedBoundary p r d).iterate a).point v))<ε :=
  exists_embeddedCubeBoundary_radial_fine (affineDiskFixedCoordinates p r d) ε hε

end AsymptoticSierksma
