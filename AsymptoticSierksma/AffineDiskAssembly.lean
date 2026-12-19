module
public import AsymptoticSierksma.AffineDiskBadFaces
public import AsymptoticSierksma.SelectionPersistence
public import AsymptoticSierksma.PrimeSierksmaExact
public import AsymptoticSierksma.AffineBoundedSkeleton

/-! Final finite assembly and perturbation transfer for the affine disk route.
The relative bad-face primitive is the explicitly isolated geometric input. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The literal affine all-r estimate follows from the invariant primitive
on actual bad input faces. No supported-cochain or rank premise remains. -/
theorem affineDisk_count_of_bad_primitives (r p d k:ℕ) [Fact p.Prime] [NeZero r]
    (hp:2<p) (hpr:p≤r) (hk:0<k) (hdim:(p-1)*(d+1)=2*k) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→D)
    (hprimitive:∀t:Fin ((r-1)*(d+1)+1)→ZMod p,
      ∃φ:List (Fin (2*k+1)×ZMod p)→ZMod p,
        (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
          φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
        ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
          affineDiskBadFace (r:=r) d f t (2*k) σ→
          carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  classical
  choose φ hinv hexact using hprimitive
  have hs (t:Fin ((r-1)*(d+1)+1)→ZMod p) :=
    affineDisk_supported_cochain_of_bad_primitive (by omega:0<2*k) d f t
      (carryCupCochain p k) (φ t) (hinv t) (hexact t)
  choose u v hu hgood using hs
  apply affineDisk_partition_count_of_cohomologous_cochains r p d k hp hpr hk hdim
    f u (fun _=>1) (fun _=>one_ne_zero)
  · intro t
    refine ⟨-v t,?_⟩
    rw [hu t,map_neg,one_smul,sub_eq_add_neg]
  · intro t w hw
    have h := (affineDiskGoodWord_cast d f t hdim.symm (Fin.cons 0 w)).mp (hgood t (Fin.cons 0 w) hw)
    have he := finCons_cast hdim.symm (0:ZMod p) w
    rw [he] at h
    exact h

/-- Enlarging the set of successful full colorings enlarges the actual
unordered partition count. -/
theorem tverbergPartitionCount_mono_success (n r:ℕ) [NeZero r] {D E:Type*}
    (f:RealSimplex (Fin (n+1))→D) (g:RealSimplex (Fin (n+1))→E)
    (h:∀w,SuccessfulColoring (Fin (n+1)) (Fin r) f w→
      SuccessfulColoring (Fin (n+1)) (Fin r) g w) :
    tverbergPartitionCount n r f≤tverbergPartitionCount n r g := by
  classical
  apply Finset.card_le_card
  intro P hP
  simp only [tverbergPartitionCount,successfulColoringPartitions,Finset.mem_image,
    rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hP ⊢
  obtain ⟨w,⟨hw0,hw⟩,he⟩ := hP
  exact ⟨w,⟨hw0,h w hw⟩,he⟩

/-- A finite affine partition lower bound proved on any dense family extends
to every configuration, including all coincidences and boundary witnesses. -/
theorem affine_partition_bound_of_dense (n r L K:ℕ) [NeZero r]
    {E:Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (S:Set (Fin (n+1)→E)) (hS:Dense S)
    (hbound:∀y∈S,L≤K*tverbergPartitionCount n r (affineSimplexMap y))
    (x:Fin (n+1)→E) : L≤K*tverbergPartitionCount n r (affineSimplexMap x) := by
  obtain ⟨y,hyS,hy⟩ := hS.inter_nhds_nonempty (eventually_affine_successfulColorings_subset
    (C:=Fin r) x)
  exact (hbound y hyS).trans (Nat.mul_le_mul_left K
    (tverbergPartitionCount_mono_success n r (affineSimplexMap y) (affineSimplexMap x) hy))

/-- The zero-dimensional disk case is already the certified odd-prime theorem. -/
theorem affineDisk_point_case (p d:ℕ) [Fact p.Prime] (hp:2<p)
    (x:Fin ((p-1)*(d+1)+1)→Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      p.choose p*((p-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((p-1)*(d+1)) p (affineSimplexMap x) := by
  simpa only [Nat.choose_self,mul_one] using continuous_prime_sierksma p d hp
    (affineSimplexMap x) (continuous_affineSimplexMap x)

/-- The exact remaining relative-disk interface on a configuration: an
invariant original list primitive on the actual bad cyclic input faces. -/
def AffineDiskBadPrimitive (r p d k:ℕ) [Fact p.Prime]
    (x:Fin ((r-1)*(d+1)+1)→Fin d→ℝ) : Prop :=
  ∀t:Fin ((r-1)*(d+1)+1)→ZMod p,
    ∃φ:List (Fin (2*k+1)×ZMod p)→ZMod p,
      (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
        affineDiskBadFace (r:=r) d (affineSimplexMap x) t (2*k) σ→
        carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)

/-- The finite affine count for every configuration, including coincident
vertices, once the displayed relative primitive is constructed for generic
positive-dimensional disks. The point-disk case and perturbation argument
are discharged in the proof. -/
theorem affineDisk_count_of_generic_bad_primitives (r p d k:ℕ)
    [Fact p.Prime] [NeZero r] (hp:2<p) (hpr:p≤r) (hk:0<k) (hdim:(p-1)*(d+1)=2*k)
    (hrelative:p<r→∀x:Fin ((r-1)*(d+1)+1)→Fin d→ℝ,
      (∀w,SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) (affineSimplexMap x) w→
        ColoringBlocksBounded (d+1) w)→
      (∀z:DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃i,∀c,z.val.val (i,c)=0)→
        geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
      AffineDiskBadPrimitive r p d k x)
    (x:Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  by_cases he:r=p
  · subst r
    exact affineDisk_point_case p d hp x
  · have hlt:p<r := lt_of_le_of_ne hpr (Ne.symm he)
    apply affine_partition_bound_of_dense ((r-1)*(d+1)) r
      (p^((p-1)*(d+1)))
      (4^((p-1)*(d+1))*(p-1).factorial*r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1)))
      _ (dense_affine_bounded_and_properSkeleton r d (by omega)) _ x
    intro y hy
    exact affineDisk_count_of_bad_primitives r p d k hp hpr hk hdim
      (affineSimplexMap y) (hrelative hlt y hy.1 hy.2)

end AsymptoticSierksma
