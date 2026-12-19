module
public import AsymptoticSierksma.OrderedJoinListBridge
public import AsymptoticSierksma.ZeroFreeEquivariance
public import AsymptoticSierksma.SupportedCochainExtension

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

theorem OrderedJoinFace.vertexSet_delete_subset {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) :
    (σ.delete i).vertexSet ⊆ σ.vertexSet := by
  classical
  intro v hv
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
  apply List.mem_toFinset.mpr
  apply List.mem_ofFn.mpr
  exact ⟨i.succAbove j,hj⟩

theorem OrderedJoinFace.vertexSet_translate {N q : ℕ} {H : Type*}
    [AddCommGroup H] [Fintype H] (σ : OrderedJoinFace N q H) (t : H) :
    (σ.translate t).vertexSet =
      permuteDeletedJoinFace (Fin (N+1)) H (Equiv.addRight t) σ.vertexSet := by
  classical
  unfold OrderedJoinFace.vertexSet permuteDeletedJoinFace
  rw [vertexWord_translate]
  ext v
  simp

@[simp] theorem OrderedJoinFace.mem_vertexSet_top {N : ℕ} {H : Type*}
    (w : Fin (N+1) → H) (i : Fin (N+1)) (c : H) :
    (i,c) ∈ (OrderedJoinFace.top w).vertexSet ↔ w i=c := by
  classical
  change (i,c) ∈ (List.ofFn (fun j => (j,w j))).toFinset ↔ w i=c
  simp only [List.mem_toFinset,List.mem_ofFn,Prod.mk.injEq]
  exact ⟨fun ⟨j,hj,hc⟩ => hj ▸ hc, fun h => ⟨i,rfl,h⟩⟩

theorem onDeletedJoinFace_top_iff {N : ℕ} {H : Type*} [Fintype H]
    (w : Fin (N+1) → H) (z : DeletedJoin (Fin (N+1)) H) :
    OnDeletedJoinFace (Fin (N+1)) H (OrderedJoinFace.top w).vertexSet z ↔
      InColoringFacet (Fin (N+1)) H w z := by
  simp only [OnDeletedJoinFace,InColoringFacet,Prod.forall,OrderedJoinFace.mem_vertexSet_top]

/-- Zero-free top cells are exactly the unsuccessful full colorings. -/
theorem zeroFreeComplex_top_iff {N : ℕ} {H D : Type*} [Fintype H] [Nonempty H]
    (f : RealSimplex (Fin (N+1)) → D → ℝ) (w : Fin (N+1) → H) :
    (OrderedJoinFace.top w).vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f ↔
      ¬ SuccessfulColoring (Fin (N+1)) H f w := by
  change (IsDeletedJoinFace _ _ _ ∧ IsZeroFreeFace _ _ _ _) ↔ _
  rw [and_iff_right (OrderedJoinFace.top w).vertexSet_isFace]
  rw [← facet_contains_zero_iff_successfulColoring]
  simp only [IsZeroFreeFace,not_exists,not_and,onDeletedJoinFace_top_iff]

/-- Actual ordered-face membership in the closed zero-free subcomplex. -/
def zeroFreeOrderedFace {H D : Type*} [Fintype H] [Nonempty H] (N : ℕ)
    (f : RealSimplex (Fin (N+1)) → D → ℝ) (q : ℕ) (σ : OrderedJoinFace N q H) : Prop :=
  σ.vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f

theorem zeroFreeOrderedFace_delete {H D : Type*} [Fintype H] [Nonempty H]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D → ℝ)
    (q : ℕ) (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2))
    (hσ : zeroFreeOrderedFace N f (q+1) σ) : zeroFreeOrderedFace N f q (σ.delete i) := by
  exact ((zeroFreeComplex (Fin (N+1)) H f).isRelLowerSet_faces hσ).2
    (σ.vertexSet_delete_subset i) (σ.delete i).vertexSet_isFace.1

theorem zeroFreeOrderedFace_translate {H D : Type*} [AddCommGroup H] [Fintype H]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D → ℝ)
    (q : ℕ) (σ : OrderedJoinFace N q H) (t : H) :
    zeroFreeOrderedFace N f q (σ.translate t) ↔ zeroFreeOrderedFace N f q σ := by
  constructor
  · intro h
    have hh := zeroFreeComplex_permute (Fin (N+1)) H D f (Equiv.addRight (-t)) h
    rw [← OrderedJoinFace.vertexSet_translate] at hh
    have he : (σ.translate t).translate (-t) = σ := by
      apply OrderedJoinFace.ext
      · rfl
      · funext j; simp [OrderedJoinFace.translate]
    change σ.vertexSet ∈ zeroFreeComplex (Fin (N+1)) H f
    simpa only [he] using hh
  · intro h
    rw [zeroFreeOrderedFace, OrderedJoinFace.vertexSet_translate]
    exact zeroFreeComplex_permute (Fin (N+1)) H D f (Equiv.addRight t) h

/-- The geometric descent has a precise finite interface: an invariant list
primitive on zero-free cells produces a genuine supported quotient cochain. -/
theorem supported_cochain_of_zeroFree_list_primitive
    (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) {D : Type*} (f : RealSimplex (Fin (b+2)) → D → ℝ)
    (reference : OrderedJoinCochain F H (b+1) (b+1))
    (φ : List (Fin (b+2) × H) → F)
    (hinv : ∀ (σ : OrderedJoinFace (b+1) b H), zeroFreeOrderedFace (b+1) f b σ →
      ∀ t : H, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace (b+1) (b+1) H),
      zeroFreeOrderedFace (b+1) f (b+1) σ →
      reference σ = evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃ (u : OrderedJoinCochain F H (b+1) (b+1))
      (v : OrderedJoinCochain F H (b+1) b),
      u = reference - joinCoboundary F H (b+1) b v ∧
      ∀ w : Fin (b+2) → H, u (OrderedJoinFace.top w) ≠ 0 →
        SuccessfulColoring (Fin (b+2)) H f w := by
  classical
  obtain ⟨u,v,hu,hs⟩ := exists_supported_cochain_of_subcomplex_primitive F H
    (zeroFreeOrderedFace (b+1) f) (zeroFreeOrderedFace_translate (b+1) f)
    (zeroFreeOrderedFace_delete (b+1) f) b reference
    (fun σ => φ σ.val.vertexWord) (fun σ h t => hinv σ h t) (by
      intro σ h
      rw [hprimitive σ h, ← joinCoboundaryRaw_eq_listBoundary]
      rfl)
  refine ⟨u,v,hu,?_⟩
  intro w hw
  by_contra hbad
  exact hw (hs (OrderedJoinFace.top w) ((zeroFreeComplex_top_iff f w).mpr hbad))

end AsymptoticSierksma
