module
public import AsymptoticSierksma.AffineDiskWitness
public import AsymptoticSierksma.AffineBoundedDefinitions
public import AsymptoticSierksma.UnfinishedTargets

/-! The disk-independent witness count for actual unordered partitions.
The remaining geometric inputs are displayed explicitly as support and
compatible bounded-block witnesses. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Forgetting the color names of any successful coloring gives an actual
partition in the rooted enumeration; its root is normalized by a color swap. -/
theorem coloringPartition_mem_of_relabel_invariant {I C : Type*}
    [Fintype I] [Fintype C] (i₀:I) (c₀:C) (Success:(I→C)→Prop)
    (hrel:∀w,Success w→∀e:Equiv.Perm C,Success (fun i=>e (w i)))
    (w:I→C) (hw:Success w) :
    coloringPartition w∈successfulColoringPartitions i₀ c₀ Success := by
  classical
  let e := Equiv.swap (w i₀) c₀
  apply Finset.mem_image.mpr
  refine ⟨fun i=>e (w i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hrel w hw e⟩,?_⟩
  · simp [e]
  · apply Setoid.ext
    intro i j
    exact e.injective.eq_iff

/-- A fixed representative of each actually enumerated partition. -/
def partitionRepresentative {I C : Type*} [Fintype I] [Fintype C]
    (i₀:I) (c₀:C) (Success:(I→C)→Prop)
    (P:successfulColoringPartitions i₀ c₀ Success) : I→C :=
  Classical.choose (Finset.mem_image.mp P.property)

theorem partitionRepresentative_spec {I C : Type*} [Fintype I] [Fintype C]
    (i₀:I) (c₀:C) (Success:(I→C)→Prop)
    (P:successfulColoringPartitions i₀ c₀ Success) :
    Success (partitionRepresentative i₀ c₀ Success P) ∧
      coloringPartition (partitionRepresentative i₀ c₀ Success P)=P.val := by
  have h := Classical.choose_spec (Finset.mem_image.mp P.property)
  exact ⟨(Finset.mem_filter.mp h.1).2.2,h.2⟩

/-- Exact affine-disk count for actual successful partitions, conditional
only on the displayed two geometric outputs. Repeated point images are
allowed: blocks and shift constraints use the original labels. -/
theorem affineDisk_partition_count_of_support (r p d : ℕ) [NeZero p] [NeZero r]
    (hpr:p≤r) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→D)
    (good:(Fin ((r-1)*(d+1)+1)→ZMod p)→(Fin ((p-1)*(d+1))→ZMod p)→Prop)
    (hsupport:∀t,p^((p-1)*(d+1))≤4^((p-1)*(d+1))*
      (Finset.univ.filter (fun w=>good t w)).card)
    (hcover:∀t w,good t w→∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (part:Fin ((r-1)*(d+1)+1)→Fin r) (assignment:ZMod p ↪ Fin r),
      SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
        ColoringBlocksBounded (d+1) part ∧
        AffineDiskShiftCompatible (Fin.cons 0 w) o part assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  classical
  let Success := fun part:Fin ((r-1)*(d+1)+1)→Fin r=>
    SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
      ColoringBlocksBounded (d+1) part
  let partitions := successfulColoringPartitions (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success
  let rep := partitionRepresentative (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success
  have hrep (P:partitions) := partitionRepresentative_spec
    (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success P
  have hrel (w) (hw:Success w) (e:Equiv.Perm (Fin r)) : Success (fun i=>e (w i)) :=
    ⟨SuccessfulColoring.relabel _ _ hw.1 e,hw.2.relabel e⟩
  have hcount := affineDisk_count_of_cyclic_support r p d hpr (T:=partitions) rep
    (fun P c=>by
      have hb := (hrep P).1.2 c
      convert hb using 1
      congr 1
      ext i
      simp [rep]) good hsupport (by
      intro t w hw
      obtain ⟨o,part,assignment,hpart,hbounded,hc⟩ := hcover t w hw
      let P:partitions := ⟨coloringPartition part,
        coloringPartition_mem_of_relabel_invariant _ _ Success hrel part ⟨hpart,hbounded⟩⟩
      have heq : coloringPartition part=coloringPartition (rep P) := (hrep P).2.symm
      obtain ⟨e,he⟩ := exists_relabel_of_partition_eq part (rep P)
        (SuccessfulColoring.surjective _ _ hpart)
        (SuccessfulColoring.surjective _ _ (hrep P).1.1) heq
      refine ⟨o,P,assignment.trans e.toEmbedding,?_⟩
      intro j c hj
      apply hc j c
      apply e.injective
      exact (he j).trans hj)
  have hcard : Fintype.card partitions≤tverbergPartitionCount ((r-1)*(d+1)) r f := by
    rw [Fintype.card_coe]
    apply Finset.card_le_card
    intro P hP
    simp only [partitions,successfulColoringPartitions,Finset.mem_image,
      rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hP
    simp only [tverbergPartitionCount,successfulColoringPartitions,Finset.mem_image,
      rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨w,⟨hw0,hs⟩,heq⟩ := hP
    exact ⟨w,⟨hw0,hs.1⟩,heq⟩
  exact hcount.trans (Nat.mul_le_mul_left _ hcard)

end AsymptoticSierksma
