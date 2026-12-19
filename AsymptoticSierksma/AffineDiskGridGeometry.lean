module
public import AsymptoticSierksma.AffineDiskGrid
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Faces of the actual grid triangulation are subfaces of the alternating
coordinate staircase simplices in adjacent grid cubes. -/
def gridComplex (L q : ℕ) : PreAbstractSimplicialComplex (Fin q→Fin (L+1)) where
  faces := {t | t.Nonempty ∧ ∃a:Fin q→Fin L,∃σ:Equiv.Perm (Fin q),
    t⊆Finset.univ.image (gridPathVertex a σ)}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1,?_⟩
    intro s hst hs
    obtain ⟨a,σ,h⟩ := ht.2
    exact ⟨hs,a,σ,hst.trans h⟩

/-- Literal boundary condition: one physical coordinate is constantly an
endpoint of the full grid. It is inherited by every nonempty subface. -/
def GridBoundaryFace {L q : ℕ} (t : Finset (Fin q→Fin (L+1))) : Prop :=
  ∃i:Fin q,(∀v∈t,(v i).val=0) ∨ (∀v∈t,(v i).val=L)

def gridBoundaryComplex (L q : ℕ) : PreAbstractSimplicialComplex (Fin q→Fin (L+1)) where
  faces := {t | t∈gridComplex L q ∧ GridBoundaryFace t}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1.1,?_⟩
    intro s hst hs
    refine ⟨((gridComplex L q).isRelLowerSet_faces ht.1).2 hst hs,?_⟩
    obtain ⟨i,hi⟩ := ht.2
    refine ⟨i,?_⟩
    rcases hi with h | h
    · exact Or.inl (fun v hv=>h v (hst hv))
    · exact Or.inr (fun v hv=>h v (hst hv))

/-- Parity rank is injective on every actual grid simplex. -/
theorem gridRank_injOn {L q : ℕ} (t : Finset (Fin q→Fin (L+1)))
    (ht : t∈gridComplex L q) : Set.InjOn gridRank (t : Set (Fin q→Fin (L+1))) := by
  classical
  obtain ⟨a,σ,hsub⟩ := ht.2
  intro u hu v hv he
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hu)
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  simp only [gridPathVertex_rank] at he
  exact congrArg (gridPathVertex a σ) (Fin.ext he)

theorem gridComplex_card_le {L q : ℕ} (t : Finset (Fin q→Fin (L+1)))
    (ht : t∈gridComplex L q) : t.card≤q+1 := by
  classical
  have hsub : t.image gridRank⊆Finset.range (q+1) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (gridRank_le v))
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injOn (gridRank_injOn t ht),Finset.card_range] using hc

/-- Every fine staircase has the manuscript's exact positions0,...,q. -/
theorem gridComplex_top_order {L q : ℕ} (t : Finset (Fin q→Fin (L+1)))
    (ht : t∈gridComplex L q) (hc : t.card=q+1) :
    ∃e:Fin (q+1)≃t,∀j,gridRank (e j).val=j.val := by
  classical
  let f : t→Fin (q+1) := fun v=>⟨gridRank v.val,Nat.lt_succ_of_le (gridRank_le v.val)⟩
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (gridRank_injOn t ht u.property v.property (congrArg Fin.val h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa using hc⟩)
  exact ⟨e.symm,fun j=>congrArg Fin.val (e.apply_symm_apply j)⟩

/-- Sup-norm mesh bound for actual fine staircase simplices. -/
theorem gridComplex_mesh {L q : ℕ} (hL : 0<L) (t : Finset (Fin q→Fin (L+1)))
    (ht : t∈gridComplex L q) : Metric.diam (gridPoint '' (t : Set (Fin q→Fin (L+1))))≤2/L := by
  classical
  obtain ⟨a,σ,hsub⟩ := ht.2
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (hsub hv)
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (hsub hw)
  exact (dist_pi_le_iff (by positivity)).mpr
    (fun i=>gridCorner_coordinate_dist hL a (gridPathSubset σ s) (gridPathSubset σ t) i)

theorem gridPoint_norm_le {L q : ℕ} (hL : 0<L) (v : Fin q→Fin (L+1)) :
    ‖gridPoint v‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  exact abs_le.mpr (gridPoint_coordinate_bounds hL v i)

/-- The entire physical realization of a boundary face lies on the sup-norm
unit sphere, including points with zero barycentric coefficients. -/
theorem gridBoundary_hull_norm {L q : ℕ} (hL : 0<L)
    (t : Finset (Fin q→Fin (L+1))) (ht : GridBoundaryFace t)
    (y : Fin q→ℝ) (hy : y∈convexHull ℝ (gridPoint '' (t : Set (Fin q→Fin (L+1))))) : ‖y‖=1 := by
  have hy_le : ‖y‖≤1 := by
    have hsub : gridPoint '' (t : Set (Fin q→Fin (L+1))) ⊆ Metric.closedBall (0 : Fin q→ℝ) 1 := by
      rintro _ ⟨v,hv,rfl⟩
      simpa using gridPoint_norm_le hL v
    have hh := convexHull_min hsub (convex_closedBall (0 : Fin q→ℝ) 1) hy
    simpa using hh
  obtain ⟨i,hi⟩ := ht
  have hLp : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have hconv (a : ℝ) : Convex ℝ {y : Fin q→ℝ | y i = a} := by
    intro u hu v hv a' b' ha hb hab
    change a'*u i+b'*v i=a
    rw [hu,hv,←add_mul,hab,one_mul]
  have hcoord : y i=1 ∨ y i = -1 := by
    rcases hi with h | h
    · right
      apply convexHull_min ?_ (hconv (-1)) hy
      rintro _ ⟨v,hv,rfl⟩
      simp [gridPoint,h v hv]
    · left
      apply convexHull_min ?_ (hconv 1) hy
      rintro _ ⟨v,hv,rfl⟩
      norm_num [gridPoint,h v hv,hLp]
  have hnorm := norm_le_pi_norm y i
  have hy_ge : 1≤‖y‖ := by rcases hcoord with h | h <;> simpa [h] using hnorm
  exact le_antisymm hy_le hy_ge

/-- A boundary face omits at least one extreme rank, so every product with
it maps into a proper output skeleton. -/
theorem gridBoundary_rank_extreme {L q : ℕ}
    (t : Finset (Fin q→Fin (L+1))) (ht : GridBoundaryFace t) :
    (∀v∈t,gridRank v<q) ∨ (∀v∈t,0<gridRank v) := by
  classical
  obtain ⟨i,hi⟩ := ht
  have hzero (v : Fin q→Fin (L+1)) (h : (v i).val%2=0) : gridRank v<q := by
    have hsum := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun j:Fin q=>(v j).val%2) (g := fun _=>1)
      (fun j _=>by omega) ⟨i,Finset.mem_univ i,by omega⟩
    simpa [gridRank] using hsum
  have hone (v : Fin q→Fin (L+1)) (h : (v i).val%2=1) : 0<gridRank v := by
    have hh := Finset.single_le_sum (f := fun j:Fin q=>(v j).val%2)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    change (v i).val%2≤gridRank v at hh
    omega
  rcases hi with h | h
  · exact Or.inl (fun v hv=>hzero v (by simp [h v hv]))
  · by_cases hL : L%2=0
    · exact Or.inl (fun v hv=>hzero v (by simp [h v hv,hL]))
    · exact Or.inr (fun v hv=>hone v (by rw [h v hv];omega))

end AsymptoticSierksma
