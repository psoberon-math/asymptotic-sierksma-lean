module
public import AsymptoticSierksma.AffineDiskGridSection
public import AsymptoticSierksma.AffineDiskGridExtension
@[expose] public section
noncomputable section
open scoped Classical
namespace AsymptoticSierksma

/-- A literal side has an inward fixed coordinate of strictly positive
magnitude, for any aligned fixed-space coordinates and any dimension indexing. -/
theorem affineGridSection_aligned_side {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0<L)
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q)
    (i : Fin q) (b : Bool) (hside : v∈affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b)) :
    ∃κ:ℝ,0<κ ∧ affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1)=
      if b then -κ else κ := by
  let z := gridCubeCoordinates (L+4) q v
  have hs : (z i).val=if b then L+4 else 0 := by
    have h := congrArg Fin.val hside
    cases b <;> simpa [z] using h
  have hz : ¬GridInnerVertex z := by
    intro h
    have hi := h i
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs <;> omega
  have hLp : (L:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hL)
  have hpoint : gridPoint (gridEvenClamp z) i=if b then 1 else -1 := by
    cases b
    · simp only [Bool.false_eq_true,ite_false] at hs ⊢
      simp [gridPoint,gridEvenClamp,hs]
    · simp only [ite_true] at hs ⊢
      have hclamp : (gridEvenClamp z i).val=L := by
        change min L ((z i).val-2)=L
        omega
      simp only [gridPoint,hclamp]
      field_simp
      norm_num
  have hne : e (gridPoint (gridEvenClamp z))≠0 := by
    intro he
    have he' := congrArg (fun y : affineEuclideanFixedSpace (ZMod p) F (Option D) =>
      y.val (Sum.inr (iF i).2,(iF i).1)) he
    rw [halign] at he'
    cases b <;> simp [hpoint] at he'
  refine ⟨‖e (gridPoint (gridEvenClamp z))‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr hne),?_⟩
  change (if GridInnerVertex z then _ else -(affineGridVertexDirection e z).val)
    (Sum.inr (iF i).2,(iF i).1)=_
  rw [ite_eq_right_iff.mpr (fun h => (hz h).elim)]
  change -(‖e (gridPoint (gridEvenClamp z))‖⁻¹ *
    (e (gridPoint (gridEvenClamp z))).val (Sum.inr (iF i).2,(iF i).1))=_
  rw [halign,hpoint]
  cases b <;> simp

/-- The sign form of the aligned side identity. -/
theorem affineGridSection_aligned_side_sign {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0<L)
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ZMod p)
    (v : affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q)
    (i : Fin q) (b : Bool) (hside : v∈affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b)) :
    if b then affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1)<0
      else 0<affineGridSectionVertex x e t v (Sum.inr (iF i).2,(iF i).1) := by
  obtain ⟨κ,hκ,hv⟩ := affineGridSection_aligned_side hL x e iF halign t v i b hside
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv ⊢ <;> rw [hv] <;> linarith

/-- Strict coordinate-side signs persist on the actual convex hull of every
side face, for arbitrary aligned coordinates. -/
theorem affineGridSection_aligned_side_hull_sign {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0<L)
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ZMod p)
    (s : Set (affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q))
    (i : Fin q) (b : Bool) (hside : s⊆affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b))
    (y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))
    (hy : y∈convexHull ℝ (affineGridSectionVertex x e t '' s)) :
    if b then y (Sum.inr (iF i).2,(iF i).1)<0 else 0<y (Sum.inr (iF i).2,(iF i).1) := by
  have hlinear : IsLinearMap ℝ (fun y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) =>
      y (Sum.inr (iF i).2,(iF i).1)) := ⟨fun _ _=>rfl,fun _ _=>rfl⟩
  cases b
  · apply convexHull_min (t:={y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) |
        0<y (Sum.inr (iF i).2,(iF i).1)}) ?_ (convex_halfSpace_gt hlinear 0) hy
    rintro _ ⟨v,hv,rfl⟩
    exact affineGridSection_aligned_side_sign hL x e iF halign t v i false (hside hv)
  · apply convexHull_min (t:={y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D) |
        y (Sum.inr (iF i).2,(iF i).1)<0}) ?_ (convex_halfSpace_lt hlinear 0) hy
    rintro _ ⟨v,hv,rfl⟩
    exact affineGridSection_aligned_side_sign hL x e iF halign t v i true (hside hv)

/-- Positive magnitude form for direct use by the fixed sign-chart adapter. -/
theorem affineGridSection_aligned_side_hull {L m q p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D] (hL : 0<L)
    (x : Fin (m+q+1)→D→ℝ)
    (e : (Fin q→ℝ) ≃ₗ[ℝ] affineEuclideanFixedSpace (ZMod p) F (Option D))
    (iF : Fin q≃Option D×F)
    (halign : ∀z i,(e z).val (Sum.inr (iF i).2,(iF i).1)=z i)
    (t : Fin (m+q+1)→ZMod p)
    (s : Set (affineGridCubeSlots (L+4) (Fin (m+1)×ZMod p) q))
    (i : Fin q) (b : Bool) (hside : s⊆affineGridSideSet (V:=Fin (m+1)×ZMod p) (L+4) q (i,b))
    (y : EuclideanSpace ℝ ((ZMod p⊕F)×Option D))
    (hy : y∈convexHull ℝ (affineGridSectionVertex x e t '' s)) :
    ∃κ:ℝ,0<κ ∧ y (Sum.inr (iF i).2,(iF i).1)=if b then -κ else κ := by
  have h := affineGridSection_aligned_side_hull_sign hL x e iF halign t s i b hside y hy
  cases b
  · exact ⟨_,h,rfl⟩
  · exact ⟨-y (Sum.inr (iF i).2,(iF i).1),neg_pos.mpr h,by simp⟩

end AsymptoticSierksma
