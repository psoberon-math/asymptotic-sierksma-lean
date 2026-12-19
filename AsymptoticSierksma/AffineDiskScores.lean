module
public import AsymptoticSierksma.AffineDiskModel
public import AsymptoticSierksma.AffineDiskSpaces
@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace AsymptoticSierksma

/-- Scores are unchanged by a color permutation that fixes the direction. -/
theorem affineSarkariaScore_relabel {I C D : Type*} [Fintype C] [Fintype D]
    (x : I → D → ℝ) (i : I) (e : Equiv.Perm C)
    (v : EuclideanSpace ℝ (C × Option D))
    (hv : ∀c j,v (e c,j)=v (c,j)) (c : C) :
    affineSarkariaScore x i v (e c)=affineSarkariaScore x i v c := by
  unfold affineSarkariaScore
  rw [PiLp.inner_apply,PiLp.inner_apply]
  let ee : C × Option D ≃ C × Option D := Equiv.prodCongr e (Equiv.refl _)
  rw [←Equiv.sum_comp ee (fun cj =>
    ⟪affineSarkariaEuclideanVertex x i (e c) cj,v cj⟫_ℝ)]
  apply Finset.sum_congr rfl
  rintro ⟨c',j⟩ _
  change ⟪affineSarkariaVertex x i (e c) (e c') j,v (e c',j)⟫_ℝ =
    ⟪affineSarkariaVertex x i c c' j,v (c',j)⟫_ℝ
  rw [affineSarkariaVertex_relabel,hv]

/-- In the fixed subspace the score is constant on the moving orbit. -/
theorem affineSarkariaScore_moving_eq {I C F D : Type*}
    [Fintype C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I)
    (v : affineEuclideanFixedSpace C F (Option D)) (a b : C) :
    affineSarkariaScore x i v.val (Sum.inl a)=
      affineSarkariaScore x i v.val (Sum.inl b) := by
  let e : Equiv.Perm (C ⊕ F) := Equiv.sumCongr (Equiv.swap a b) (Equiv.refl _)
  have h := affineSarkariaScore_relabel x i e v.val (by
    intro c j
    cases c with
    | inl c => exact v.property.2 _ _ j
    | inr c => rfl) (Sum.inl a)
  simpa [e] using h.symm

/-- Some color orbit has nonpositive score at every original position and
fixed direction, since all color scores sum to zero. -/
theorem exists_affineSarkariaScore_nonpos {I C D : Type*}
    [Fintype C] [Nonempty C] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : EuclideanSpace ℝ (C × Option D)) :
    ∃c,affineSarkariaScore x i v c≤0 := by
  by_contra! h
  have hp : 0 < ∑c,affineSarkariaScore x i v c :=
    Finset.sum_pos (fun c _ => h c) Finset.univ_nonempty
  rw [affineSarkariaScore_sum] at hp
  exact lt_irrefl _ hp

/-- Translation on the moving colors and identity on every fixed color. -/
def affineDiskColorShift (C F : Type*) [AddGroup C] (t : C) : Equiv.Perm (C ⊕ F) :=
  Equiv.sumCongr (Equiv.addRight t) (Equiv.refl _)

/-- Choose one nonpositive color and retain its orbit; the input moving color
is used precisely when that chosen orbit is moving. -/
def affineDiskBoundaryColor {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) : C ⊕ F :=
  match Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) with
  | Sum.inl _ => Sum.inl a
  | Sum.inr c => Sum.inr c

theorem affineDiskBoundaryColor_nonpos {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) :
    affineSarkariaScore x i v.val (affineDiskBoundaryColor x i v a)≤0 := by
  have h := Classical.choose_spec (exists_affineSarkariaScore_nonpos x i v.val)
  unfold affineDiskBoundaryColor
  split
  · rename_i b hb
    rw [hb] at h
    exact (affineSarkariaScore_moving_eq x i v a b).trans_le h
  · rename_i b hb
    simpa only [hb] using h

/-- The boundary color choice is a genuine equivariant map from the moving
orbit, not merely a choice of representatives. -/
theorem affineDiskBoundaryColor_equivariant {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D))
    (a t : C) :
    affineDiskBoundaryColor x i v (a+t)=
      affineDiskColorShift C F t (affineDiskBoundaryColor x i v a) := by
  unfold affineDiskBoundaryColor
  split <;> rfl

/-- Independent shifts at output positions preserve every nonpositive score. -/
theorem affineDiskBoundaryColor_shift_nonpos {I C F D : Type*}
    [Fintype C] [AddGroup C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D))
    (a t : C) :
    affineSarkariaScore x i v.val
      (affineDiskColorShift C F t (affineDiskBoundaryColor x i v a))≤0 := by
  rw [←affineDiskBoundaryColor_equivariant]
  exact affineDiskBoundaryColor_nonpos x i v (a+t)

end AsymptoticSierksma
