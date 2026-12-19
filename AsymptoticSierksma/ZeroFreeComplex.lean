module
public import AsymptoticSierksma.TestMapZeros
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

/-- Finite nonempty faces of the ordered deleted join: at most one color at
each original position. -/
def IsDeletedJoinFace (s : Finset (I × C)) : Prop :=
  s.Nonempty ∧ ∀ i c d, (i,c) ∈ s → (i,d) ∈ s → c = d

def deletedJoinComplex : AbstractSimplicialComplex (I × C) where
  faces := {s | IsDeletedJoinFace I C s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, fun i c d hc hd => hs.2 i c d (hts hc) (hts hd)⟩
  singleton_mem := by
    intro v
    classical
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro i c d hc hd
    have h := (Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm
    exact congrArg Prod.snd h

/-- The closed geometric face, including its whole boundary. -/
def OnDeletedJoinFace (s : Finset (I × C)) (z : DeletedJoin I C) : Prop :=
  ∀ ic, ic ∉ s → z.val.val ic = 0

theorem onDeletedJoinFace_mono {s t : Finset (I × C)} (hst : s ⊆ t)
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C s z) :
    OnDeletedJoinFace I C t z :=
  fun ic hic => hz ic (fun his => hic (hst his))

theorem isClosed_onDeletedJoinFace (s : Finset (I × C)) :
    IsClosed {z : DeletedJoin I C | OnDeletedJoinFace I C s z} := by
  simp only [OnDeletedJoinFace, Set.ofPred_forall]
  refine isClosed_iInter fun ic => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_simplex_coordinate (I × C) ic).comp continuous_subtype_val)
    continuous_const

variable {D : Type*} [Nonempty I] [Nonempty C]

/-- A face is zero-free only when its entire closed realization avoids zeros. -/
def IsZeroFreeFace (f : RealSimplex I → D → ℝ) (s : Finset (I × C)) : Prop :=
  ∀ z : DeletedJoin I C, OnDeletedJoinFace I C s z → geometricTestMap I C D f z ≠ 0

/-- The actual closed zero-free faces form a subcomplex, without a
transversality or genericity assumption. -/
def zeroFreeComplex (f : RealSimplex I → D → ℝ) : PreAbstractSimplicialComplex (I × C) where
  faces := {s | IsDeletedJoinFace I C s ∧ IsZeroFreeFace I C f s}
  isRelLowerSet_faces := by
    rintro s ⟨hs,hzero⟩
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨⟨ht, fun i c d hc hd => hs.2 i c d (hts hc) (hts hd)⟩, ?_⟩
    intro z hz
    exact hzero z (onDeletedJoinFace_mono I C hts hz)

theorem zeroFreeComplex_le (f : RealSimplex I → D → ℝ) :
    zeroFreeComplex I C f ≤ (deletedJoinComplex I C).toPreAbstractSimplicialComplex :=
  fun _ hs => hs.1

/-- The realization of the zero-free subcomplex. -/
def InZeroFreeRealization (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) : Prop :=
  ∃ s : Finset (I × C), s ∈ zeroFreeComplex I C f ∧ OnDeletedJoinFace I C s z

theorem testMap_ne_zero_on_zeroFreeRealization (f : RealSimplex I → D → ℝ)
    {z : DeletedJoin I C} (hz : InZeroFreeRealization I C f z) :
    geometricTestMap I C D f z ≠ 0 := by
  obtain ⟨s,hs,hzs⟩ := hz
  exact hs.2 z hzs

instance : CompactSpace (DeletedJoin I C) :=
  (parametersToDeletedJoin_surjective I C).compactSpace (continuous_parametersToDeletedJoin I C)

theorem isClosed_zeroFreeRealization (f : RealSimplex I → D → ℝ) :
    IsClosed {z : DeletedJoin I C | InZeroFreeRealization I C f z} := by
  classical
  have he : {z : DeletedJoin I C | InZeroFreeRealization I C f z} =
      ⋃ s : {s : Finset (I × C) // s ∈ zeroFreeComplex I C f},
        {z | OnDeletedJoinFace I C s.val z} := by
    ext z
    simp only [Set.mem_setOf_eq, InZeroFreeRealization, Set.mem_iUnion]
    exact ⟨fun ⟨s,hs,hz⟩ => ⟨⟨s,hs⟩,hz⟩, fun ⟨s,hz⟩ => ⟨s.val,s.property,hz⟩⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun s => isClosed_onDeletedJoinFace I C s.val)

/-- Compactness needed for finite equivariant simplicial approximation. -/
instance (f : RealSimplex I → D → ℝ) :
    CompactSpace {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  isCompact_iff_compactSpace.mp (isClosed_zeroFreeRealization I C f).isCompact

end AsymptoticSierksma
