module
public import AsymptoticSierksma.AffineDiskShiftCount
public import Mathlib.Data.Fintype.Powerset

/-! Actual staircase orders and moving-color constraints for the affine disk.
They depend on the step order and chosen partition, never on a disk simplex. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Select the m input-direction steps among the n staircase steps. -/
abbrev AffineDiskStepOrder (n m : ℕ) := {s : Finset (Fin n) // s.card=m}

@[simp] theorem card_affineDiskStepOrder (n m : ℕ) :
    Fintype.card (AffineDiskStepOrder n m)=n.choose m := by
  simp [AffineDiskStepOrder]

/-- The input position at an output vertex is the number of earlier input steps. -/
def affineDiskInputPosition {n m : ℕ} (o : AffineDiskStepOrder n m)
    (j : Fin (n+1)) : Fin (m+1) :=
  ⟨(o.val.filter (fun i=>i.val<j.val)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq o.property)⟩

@[simp] theorem affineDiskInputPosition_zero {n m : ℕ} (o : AffineDiskStepOrder n m) :
    affineDiskInputPosition o 0=0 := by
  apply Fin.ext
  simp [affineDiskInputPosition]

/-- Positions in the chosen moving blocks, retaining their original labels. -/
def affineDiskMovingPositions {n r p : ℕ} [NeZero p]
    (part : Fin (n+1)→Fin r) (assignment : ZMod p ↪ Fin r) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun j=>part j∈Finset.univ.map assignment)

/-- The required independent shift at every position assigned to a moving block. -/
def affineDiskForcedShift {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→Fin r) (assignment : ZMod p ↪ Fin r) (j : Fin (n+1)) : ZMod p :=
  if h : ∃c,assignment c=part j then Classical.choose h-u (affineDiskInputPosition o j) else 0

/-- Exact compatibility of shifted input colors with the assigned partition blocks. -/
def AffineDiskShiftCompatible {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→Fin r) (assignment : ZMod p ↪ Fin r)
    (t : Fin (n+1)→ZMod p) : Prop :=
  ∀j c,part j=assignment c→t j=c-u (affineDiskInputPosition o j)

theorem affineDiskShiftCompatible_iff {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→Fin r) (assignment : ZMod p ↪ Fin r)
    (t : Fin (n+1)→ZMod p) :
    AffineDiskShiftCompatible u o part assignment t ↔
      t∈prescribedShifts (affineDiskMovingPositions part assignment)
        (affineDiskForcedShift u o part assignment) := by
  classical
  simp only [prescribedShifts,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h j hj
    obtain ⟨c,_,hc⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hj).2
    have hex : ∃c,assignment c=part j := ⟨c,hc⟩
    rw [affineDiskForcedShift,dite_eq_left hex]
    exact h j (Classical.choose hex) (Classical.choose_spec hex).symm
  · intro h j c hc
    have hj : j∈affineDiskMovingPositions part assignment := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_map.mpr ⟨c,Finset.mem_univ _,hc.symm⟩⟩
    have hex : ∃c,assignment c=part j := ⟨c,hc.symm⟩
    have hchoose : Classical.choose hex=c := assignment.injective
      ((Classical.choose_spec hex).trans hc)
    simpa only [affineDiskForcedShift,dite_eq_left hex,hchoose] using h j hj

/-- Every selected p-block assignment forces at least m+1 independent positions. -/
theorem card_affineDiskMovingPositions_ge (r p d : ℕ) [NeZero p] (hpr:p≤r)
    (part : Fin ((r-1)*(d+1)+1)→Fin r) (assignment : ZMod p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤d+1) :
    (p-1)*(d+1)+1≤(affineDiskMovingPositions part assignment).card := by
  apply card_selectedPositions_ge r p d (NeZero.pos p) hpr part _ _ hpart
  simp [ZMod.card]

/-- The finite shift bound for the exact colors of an arbitrary staircase.
No general-position or distinct-point assumption enters this combinatorial result. -/
theorem card_affineDiskCompatibleShifts_le (r p d : ℕ) [NeZero p] (hpr:p≤r)
    (u : Fin ((p-1)*(d+1)+1)→ZMod p)
    (o : AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
    (part : Fin ((r-1)*(d+1)+1)→Fin r) (assignment : ZMod p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤d+1) :
    (Finset.univ.filter (AffineDiskShiftCompatible u o part assignment)).card≤
      p^((r-1)*(d+1)-(p-1)*(d+1)) := by
  have he : Finset.univ.filter (AffineDiskShiftCompatible u o part assignment)=
      prescribedShifts (affineDiskMovingPositions part assignment)
        (affineDiskForcedShift u o part assignment) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,affineDiskShiftCompatible_iff]
  rw [he]
  exact card_prescribedShifts_le p _ _ _ _
    (card_affineDiskMovingPositions_ge r p d hpr part assignment hpart)

/-- Exact witness counting for the affine disk. The hypotheses are the two
outputs of its relative cyclic cochain: uniform support and a compatible
bounded-block partition for every supported word. No disk triangulation size
appears in the result. -/
theorem affineDisk_count_of_cyclic_support (r p d : ℕ) [NeZero p] (hpr:p≤r)
    {T : Type*} [Fintype T]
    (part : T→Fin ((r-1)*(d+1)+1)→Fin r)
    (hpart : ∀b c,(Finset.univ.filter (fun i=>part b i=c)).card≤d+1)
    (good : (Fin ((r-1)*(d+1)+1)→ZMod p)→(Fin ((p-1)*(d+1))→ZMod p)→Prop)
    (hsupport : ∀t,p^((p-1)*(d+1))≤4^((p-1)*(d+1))*
      (Finset.univ.filter (fun w=>good t w)).card)
    (hcover : ∀t w,good t w→∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (b:T) (assignment:ZMod p ↪ Fin r),
      AffineDiskShiftCompatible (Fin.cons 0 w) o (part b) assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T := by
  classical
  let J := AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)) × T × (ZMod p ↪ Fin r)
  let s := fun (_:Fin ((p-1)*(d+1))→ZMod p) (j:J)=>
    affineDiskMovingPositions (part j.2.1) j.2.2
  let v := fun (w:Fin ((p-1)*(d+1))→ZMod p) (j:J)=>
    affineDiskForcedShift (Fin.cons 0 w) j.1 (part j.2.1) j.2.2
  have hfac : p.factorial=p*(p-1).factorial := by
    have hp : p=p-1+1 := by have := NeZero.pos p;omega
    conv_lhs => rw [hp,Nat.factorial_succ]
    rw [← hp]
  have hJ : Fintype.card J=p*((p-1).factorial*r.choose p*
      ((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T) := by
    simp only [J,Fintype.card_prod,card_affineDiskStepOrder,Fintype.card_embedding_eq,
      Fintype.card_fin,ZMod.card,Nat.descFactorial_eq_factorial_mul_choose,hfac]
    ring
  have h := affineDiskShift_count_of_support p ((r-1)*(d+1)) ((p-1)*(d+1))
    ((p-1).factorial*r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hpr 1))
    (by simp) hJ good s v
    (fun w j=>card_affineDiskMovingPositions_ge r p d hpr (part j.2.1) j.2.2 (hpart j.2.1))
    (by
      intro t w hw
      obtain ⟨o,b,assignment,hc⟩ := hcover t w hw
      exact ⟨(o,b,assignment),(affineDiskShiftCompatible_iff _ _ _ _ _).mp hc⟩)
    hsupport
  simpa only [Nat.mul_assoc] using h

end AsymptoticSierksma
