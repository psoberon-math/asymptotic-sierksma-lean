module
public import AsymptoticSierksma.GeometricPartitionCount
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Relabeling colors retains exactly the same blocks of original labels. -/
theorem coloringPartition_equiv {I C D : Type*} (e : C ≃ D) (c : I→C) :
    coloringPartition (e ∘ c) = coloringPartition c := by
  apply Setoid.ext
  intro i j
  exact e.injective.eq_iff

/-- Equality of the actual sets of partitions under a root-preserving color
bijection and the corresponding relabeling of the success predicate. -/
theorem successfulColoringPartitions_equiv {I C D : Type*}
    [Fintype I] [Fintype C] [Fintype D] (i₀ : I) (c₀ : C) (d₀ : D)
    (e : C≃D) (he : e c₀=d₀)
    (SC : (I→C)→Prop) (SD : (I→D)→Prop)
    (hS : ∀c,SC c ↔ SD (e ∘ c)) :
    successfulColoringPartitions i₀ c₀ SC = successfulColoringPartitions i₀ d₀ SD := by
  classical
  ext P
  simp only [successfulColoringPartitions,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,hP⟩
    refine ⟨e ∘ c,?_,(coloringPartition_equiv e c).trans hP⟩
    simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hc ⊢
    exact ⟨by simp [Function.comp_apply,hc.1,he],(hS c).mp hc.2⟩
  · rintro ⟨d,hd,hP⟩
    refine ⟨e.symm ∘ d,?_,(coloringPartition_equiv e.symm d).trans hP⟩
    simp only [rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hd ⊢
    refine ⟨?_,(hS (e.symm ∘ d)).mpr ?_⟩
    · simp [Function.comp_apply,hd.1,←he]
    · simpa only [Function.comp_def,e.apply_symm_apply] using hd.2

/-- Common-image points are transported by the inverse color bijection;
original vertex labels and their actual blocks remain fixed. -/
theorem SuccessfulColoring.equiv_iff {I C D Y : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (f : RealSimplex I→Y) (e : C≃D) (c : I→C) :
    SuccessfulColoring I C f c ↔ SuccessfulColoring I D f (e ∘ c) := by
  constructor
  · rintro ⟨x,hx,hf⟩
    refine ⟨fun d=>x (e.symm d),?_,fun d d'=>hf _ _⟩
    intro d i hi
    apply hx (e.symm d) i
    intro h
    exact hi (by simp [Function.comp_apply,h])
  · rintro ⟨x,hx,hf⟩
    refine ⟨fun c=>x (e c),?_,fun c c'=>hf _ _⟩
    intro d i hi
    exact hx (e d) i (fun he=>hi (e.injective he))

/-- The partition finsets themselves, not just their cardinalities, are
independent of the names and representation of the color type. -/
theorem geometric_partitions_equiv {I C D Y : Type*}
    [Fintype I] [Fintype C] [Fintype D]
    (f : RealSimplex I→Y) (i₀ : I) (c₀ : C) (d₀ : D)
    (e : C≃D) (he : e c₀=d₀) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ d₀ (SuccessfulColoring I D f) :=
  successfulColoringPartitions_equiv i₀ c₀ d₀ e he _ _
    (fun c=>SuccessfulColoring.equiv_iff f e c)

/-- Changing the distinguished root color also retains the exact partition set. -/
theorem geometric_partitions_root_color {I C Y : Type*} [Fintype I] [Fintype C]
    (f : RealSimplex I→Y) (i₀ : I) (c₀ d₀ : C) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ d₀ (SuccessfulColoring I C f) := by
  classical
  exact geometric_partitions_equiv f i₀ c₀ d₀ (Equiv.swap c₀ d₀) (by simp)

/-- A finite color type can be identified with `Fin r` while sending any
specified root color to zero. -/
def rootedColorEquivFin {C : Type*} [Fintype C] (c₀ : C)
    (r : ℕ) [NeZero r] (hcard : Fintype.card C=r) : C≃Fin r :=
  let e := Fintype.equivFinOfCardEq hcard
  e.trans (Equiv.swap (e c₀) 0)

@[simp] theorem rootedColorEquivFin_root {C : Type*} [Fintype C] (c₀ : C)
    (r : ℕ) [NeZero r] (hcard : Fintype.card C=r) :
    rootedColorEquivFin c₀ r hcard c₀=0 := by
  simp [rootedColorEquivFin]

/-- Canonical comparison to the original-label partition set using `Fin r`. -/
theorem geometric_partitions_fin {I C Y : Type*} [Fintype I] [Fintype C]
    (f : RealSimplex I→Y) (i₀ : I) (c₀ : C) (r : ℕ) [NeZero r]
    (hcard : Fintype.card C=r) :
    successfulColoringPartitions i₀ c₀ (SuccessfulColoring I C f) =
      successfulColoringPartitions i₀ (0:Fin r) (SuccessfulColoring I (Fin r) f) :=
  geometric_partitions_equiv f i₀ c₀ 0 (rootedColorEquivFin c₀ r hcard)
    (rootedColorEquivFin_root c₀ r hcard)

end AsymptoticSierksma
