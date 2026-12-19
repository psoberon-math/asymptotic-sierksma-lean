module

public import Mathlib.Data.Setoid.Partition
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic

/-! Exact rooted-coloring multiplicities for unordered partitions of labeled vertices. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A full coloring uses every color and fixes the distinguished root color. -/
abbrev RootedFullColoring {I C : Type*} (i₀ : I) (c₀ : C) :=
  {c : I → C // Function.Surjective c ∧ c i₀ = c₀}

/-- The actual unordered partition of the original labels into color fibers. -/
def coloringPartition {I C : Type*} (c : I → C) : Setoid I := Setoid.ker c

/-- Two surjective colorings have exactly the same blocks iff they differ
by a permutation of the colors. -/
theorem exists_relabel_of_partition_eq {I C : Type*} (c d : I → C)
    (hc : Function.Surjective c) (hd : Function.Surjective d)
    (hpart : coloringPartition c = coloringPartition d) :
    ∃ e : Equiv.Perm C, ∀ i, e (c i) = d i := by
  classical
  let g := Function.surjInv hc
  have hg : ∀ x, c (g x) = x := Function.rightInverse_surjInv hc
  have hrel (i j : I) : c i = c j ↔ d i = d j := by
    change (coloringPartition c).r i j ↔ (coloringPartition d).r i j
    rw [hpart]
  let f : C → C := fun x => d (g x)
  have hf (i : I) : f (c i) = d i := (hrel _ _).mp (hg (c i))
  have hinj : Function.Injective f := by
    intro x y h
    have h' := (hrel (g x) (g y)).mpr h
    simpa only [hg] using h'
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, rfl⟩ := hd y
    exact ⟨c i, hf i⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- On a finite color set, equality of the fiber partitions transfers fullness. -/
theorem surjective_of_partition_eq {I C : Type*} [Finite C] (c d : I → C)
    (hc : Function.Surjective c) (hpart : coloringPartition c = coloringPartition d) :
    Function.Surjective d := by
  let g := Function.surjInv hc
  have hg : ∀ x, c (g x) = x := Function.rightInverse_surjInv hc
  have hrel (i j : I) : c i = c j ↔ d i = d j := by
    change (coloringPartition c).r i j ↔ (coloringPartition d).r i j
    rw [hpart]
  have hinj : Function.Injective (fun x => d (g x)) := by
    intro x y h
    have h' := (hrel (g x) (g y)).mpr h
    simpa only [hg] using h'
  have hsurj := Finite.surjective_of_injective hinj
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨g x, hx⟩

/-- A fixed point removes exactly one factor from the permutation factorial. -/
theorem card_root_fixing_permutations {C : Type*} [Fintype C] (c₀ : C) :
    Nat.card {e : Equiv.Perm C // e c₀ = c₀} = Nat.factorial (Fintype.card C - 1) := by
  classical
  let : Nonempty C := ⟨c₀⟩
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm C) c₀
  have horbit : Fintype.card (MulAction.orbit (Equiv.Perm C) c₀) = Fintype.card C := by
    rw [MulAction.orbit_eq_univ]
    simp
  rw [horbit, Fintype.card_perm] at h
  have hcard : 0 < Fintype.card C := Fintype.card_pos
  have he : Fintype.card C = (Fintype.card C - 1) + 1 := by omega
  rw [he, Nat.factorial_succ] at h
  have hc := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card C - 1 + 1) h
  have heq : ↥(MulAction.stabilizer (Equiv.Perm C) c₀) ≃ {e : Equiv.Perm C // e c₀ = c₀} :=
    Equiv.subtypeEquivRight (fun e => Iff.rfl)
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr heq]
  exact hc

/-- The rooted colorings with the same unordered partition as a fixed full
rooted coloring are exactly its relabelings by root-fixing permutations. -/
def rootedColoringFiberEquiv {I C : Type*} (i₀ : I) (c₀ : C)
    (c : RootedFullColoring i₀ c₀) :
    {e : Equiv.Perm C // e c₀ = c₀} ≃
      {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} := by
  classical
  let f : {e : Equiv.Perm C // e c₀ = c₀} →
      {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} :=
    fun e => ⟨⟨fun i => e.val (c.val i), e.val.surjective.comp c.property.1,
      by
        change e.val (c.val i₀) = c₀
        rw [c.property.2]
        exact e.property⟩, by
        apply Setoid.ext
        intro i j
        exact e.val.injective.eq_iff⟩
  apply Equiv.ofBijective f
  constructor
  · intro e e' h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨i, rfl⟩ := c.property.1 x
    exact congrFun (congrArg (fun z => z.val.val) h) i
  · intro d
    obtain ⟨e, he⟩ := exists_relabel_of_partition_eq c.val d.val.val
      c.property.1 d.val.property.1 d.property.symm
    have he0 : e c₀ = c₀ := by simpa only [c.property.2, d.val.property.2] using he i₀
    refine ⟨⟨e,he0⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact funext he

/-- Each genuine unordered partition represented by a full rooted coloring
has exactly `(number of colors - 1)!` rooted full colorings. -/
theorem rootedColoring_fiber_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (c : RootedFullColoring i₀ c₀) :
    Nat.card {d : RootedFullColoring i₀ c₀ // coloringPartition d.val = coloringPartition c.val} =
      Nat.factorial (Fintype.card C - 1) := by
  rw [← Nat.card_congr (rootedColoringFiberEquiv i₀ c₀ c)]
  exact card_root_fixing_permutations c₀

/-- Exact counting over any collection closed under relabeling of blocks. -/
theorem rootedColoring_count_of_partition_invariant {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq (Setoid I)]
    (i₀ : I) (c₀ : C) (S : Finset (RootedFullColoring i₀ c₀))
    (hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S) :
    S.card = Nat.factorial (Fintype.card C - 1) *
      (S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val)).card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) S]
  have hf : ∀ P ∈ S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val),
      (S.filter (fun d => coloringPartition d.val = P)).card =
        Nat.factorial (Fintype.card C - 1) := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
    have he : S.filter (fun d => coloringPartition d.val = coloringPartition c.val) =
        Finset.univ.filter (fun d => coloringPartition d.val = coloringPartition c.val) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨hS c hc d h, h⟩⟩
    rw [he]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
      rootedColoring_fiber_card i₀ c₀ c
  rw [Finset.sum_congr rfl hf]
  simp [mul_comm]

/-- The finite set of actual unordered partitions of the labels into exactly
`card C` nonempty blocks, specified by any full rooted coloring. -/
def unorderedColorPartitions {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) : Finset (Setoid I) := by
  classical
  exact Finset.univ.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val)

/-- Membership in the unordered-partition set says exactly that the quotient
has the required number of blocks, with no enumeration of those blocks. -/
theorem mem_unorderedColorPartitions_iff {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (P : Setoid I) :
    P ∈ unorderedColorPartitions i₀ c₀ ↔ Nat.card (Quotient P) = Fintype.card C := by
  classical
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective c.val c.property.1)).trans
      (Nat.card_eq_fintype_card (α := C))
  · intro h
    have hcard : Fintype.card (Quotient P) = Fintype.card C := by
      simpa only [Nat.card_eq_fintype_card] using h
    let e : Quotient P ≃ C := Fintype.equivOfCardEq hcard
    let q : I → Quotient P := Quotient.mk''
    let e' : Quotient P ≃ C := e.trans (Equiv.swap (e (q i₀)) c₀)
    have he0 : e' (q i₀) = c₀ := by simp [e']
    have hsurj : Function.Surjective (fun i => e' (q i)) :=
      e'.surjective.comp Quotient.mk''_surjective
    have hp : coloringPartition (fun i => e' (q i)) = P := by
      apply Setoid.ext
      intro i j
      change e' (q i) = e' (q j) ↔ P i j
      rw [e'.injective.eq_iff]
      exact Quotient.eq
    exact Finset.mem_image.mpr ⟨⟨_, hsurj, he0⟩, Finset.mem_univ _, hp⟩

/-- Exact factorial multiplicity for any property of actual unordered
partitions. The right-hand factor counts distinct equivalence relations
on the original label set, not ordered block lists. -/
theorem successful_rootedColorings_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Good : Setoid I → Prop) [DecidablePred Good] :
    Nat.card {c : RootedFullColoring i₀ c₀ // Good (coloringPartition c.val)} =
      Nat.factorial (Fintype.card C - 1) *
        ((unorderedColorPartitions i₀ c₀).filter Good).card := by
  classical
  let S : Finset (RootedFullColoring i₀ c₀) :=
    Finset.univ.filter (fun c => Good (coloringPartition c.val))
  have hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S := by
    intro c hc d hd
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, hd] using hc
  have himage : S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) =
      (unorderedColorPartitions i₀ c₀).filter Good := by
    ext P
    simp only [S, unorderedColorPartitions, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hc⟩
      exact ⟨c, hc, rfl⟩
  have h := rootedColoring_count_of_partition_invariant i₀ c₀ S hS
  rw [himage] at h
  simpa only [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- The manuscript's factor `(r-1)!`, for the original labeled vertices
`Fin (N+1)` and an arbitrary property of their unordered `r`-block partitions. -/
theorem labeled_partition_rootedColorings_card (N r : ℕ) [NeZero r]
    (Good : Setoid (Fin (N+1)) → Prop) [DecidablePred Good] :
    Nat.card {c : RootedFullColoring (0 : Fin (N+1)) (0 : Fin r) //
      Good (coloringPartition c.val)} =
      Nat.factorial (r-1) *
        ((unorderedColorPartitions (0 : Fin (N+1)) (0 : Fin r)).filter Good).card := by
  simpa only [Fintype.card_fin] using
    successful_rootedColorings_card (0 : Fin (N+1)) (0 : Fin r) Good

/-- All successful rooted colorings, as an explicit finite set of functions
on the original labeled vertices. -/
def rootedSuccessfulColorings {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun c => c i₀ = c₀ ∧ Success c)

/-- Actual unordered successful partitions, obtained by forgetting names
of colors but retaining every original vertex label. -/
def successfulColoringPartitions {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop) : Finset (Setoid I) := by
  classical
  exact (rootedSuccessfulColorings i₀ c₀ Success).image coloringPartition

/-- The factorial count directly for a property of colorings. The two
hypotheses have their literal geometric meanings: success uses every color,
and success depends only on the unordered partition of the original labels. -/
theorem rootedSuccessfulColorings_card {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop)
    (hfull : ∀ c, Success c → Function.Surjective c)
    (hpart : ∀ c d, coloringPartition c = coloringPartition d → Success c → Success d) :
    (rootedSuccessfulColorings i₀ c₀ Success).card =
      Nat.factorial (Fintype.card C - 1) *
        (successfulColoringPartitions i₀ c₀ Success).card := by
  classical
  let S : Finset (RootedFullColoring i₀ c₀) := Finset.univ.filter (fun c => Success c.val)
  have hS : ∀ c ∈ S, ∀ d, coloringPartition d.val = coloringPartition c.val → d ∈ S := by
    intro c hc d hd
    have hc' : Success c.val := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart c.val d.val hd.symm hc'⟩
  have hcount := rootedColoring_count_of_partition_invariant i₀ c₀ S hS
  have hraw : S.card = (rootedSuccessfulColorings i₀ c₀ Success).card := by
    apply Finset.card_bij (fun c _ => c.val)
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2,
        (Finset.mem_filter.mp hc).2⟩
    · intro c hc d hd h
      exact Subtype.ext h
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c, hfull c hc'.2, hc'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2⟩, rfl⟩
  have himage : S.image (fun c : RootedFullColoring i₀ c₀ => coloringPartition c.val) =
      successfulColoringPartitions i₀ c₀ Success := by
    ext P
    constructor
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
      apply Finset.mem_image.mpr
      exact ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2,
        (Finset.mem_filter.mp hc).2⟩, rfl⟩
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
      have hc' := (Finset.mem_filter.mp hc).2
      exact Finset.mem_image.mpr ⟨⟨c, hfull c hc'.2, hc'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.2⟩, rfl⟩
  rw [hraw, himage] at hcount
  exact hcount

/-- Every successful partition in the preceding count has exactly the
specified number of nonempty blocks. -/
theorem successfulColoringPartitions_card_blocks {I C : Type*} [Fintype I] [Fintype C]
    (i₀ : I) (c₀ : C) (Success : (I → C) → Prop)
    (hfull : ∀ c, Success c → Function.Surjective c)
    (P : Setoid I) (hP : P ∈ successfulColoringPartitions i₀ c₀ Success) :
    Nat.card (Quotient P) = Fintype.card C := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
  have hc' := (Finset.mem_filter.mp hc).2
  exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective c (hfull c hc'.2))).trans
    Nat.card_eq_fintype_card

end AsymptoticSierksma
