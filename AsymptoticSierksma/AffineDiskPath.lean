module
public import AsymptoticSierksma.AffineDiskWitness
public import Mathlib.Data.Fintype.Fin

/-! Actual monotone product paths for the affine fixed-direction disk.
The output position is the sum of the input position and disk rank. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The disk rank after an output step is the number of earlier non-input steps. -/
def affineDiskRank {n m : ℕ} (o:AffineDiskStepOrder n m) (j:Fin (n+1)) : Fin (n-m+1) :=
  ⟨(o.valᶜ.filter (fun i=>i.val<j.val)).card,by
    apply Nat.lt_succ_of_le
    have h := Finset.card_filter_le o.valᶜ (fun i=>i.val<j.val)
    simpa only [Finset.card_compl,Finset.card_univ,Fintype.card_fin,o.property] using h⟩

/-- At every path vertex, input position plus disk rank is exactly the
original output label, independent of which disk simplex carries the path. -/
theorem affineDisk_positions_sum {n m : ℕ} (o:AffineDiskStepOrder n m) (j:Fin (n+1)) :
    (affineDiskInputPosition o j).val+(affineDiskRank o j).val=j.val := by
  classical
  let s := Finset.univ.filter (fun i:Fin n=>i.val<j.val)
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i=>i∈o.val)
  have h₁ : s.filter (fun i=>i∈o.val)=o.val.filter (fun i=>i.val<j.val) := by
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  have h₂ : s.filter (fun i=>i∉o.val)=o.valᶜ.filter (fun i=>i.val<j.val) := by
    ext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    exact and_comm
  rw [h₁,h₂] at h
  simp only [affineDiskInputPosition,affineDiskRank]
  rw [h]
  exact Fin.card_filter_val_lt.trans (Nat.min_eq_right (Nat.le_of_lt_succ j.isLt))

@[simp] theorem affineDiskRank_zero {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskRank o 0=0 := by
  apply Fin.ext
  simp [affineDiskRank]

@[simp] theorem affineDiskInputPosition_last {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskInputPosition o (Fin.last n)=Fin.last m := by
  apply Fin.ext
  simp only [affineDiskInputPosition,Fin.val_last]
  have he : o.val.filter (fun i:Fin n=>i.val<n)=o.val := by
    ext i
    simp [i.isLt]
  rw [he,o.property]

@[simp] theorem affineDiskRank_last {n m : ℕ} (o:AffineDiskStepOrder n m) :
    affineDiskRank o (Fin.last n)=Fin.last (n-m) := by
  apply Fin.ext
  simp only [affineDiskRank,Fin.val_last]
  have he : o.valᶜ.filter (fun i:Fin n=>i.val<n)=o.valᶜ := by
    ext i
    simp [i.isLt]
  rw [he,Finset.card_compl,o.property]
  simp

/-- The complete actual product path. -/
def affineDiskPath {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Fin (n+1)→Fin (m+1)×Fin (n-m+1) := fun j=>
  (affineDiskInputPosition o j,affineDiskRank o j)

theorem affineDiskPath_injective {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Function.Injective (affineDiskPath o) := by
  intro i j hij
  have h := congrArg (fun x:Fin (m+1)×Fin (n-m+1)=>x.1.val+x.2.val) hij
  simp only [affineDiskPath,affineDisk_positions_sum] at h
  exact Fin.ext h

/-- Summing the product ranks uses every original output position exactly once. -/
theorem affineDisk_outputPosition_eq {n m : ℕ} (o:AffineDiskStepOrder n m) :
    (fun j:Fin (n+1)=>((affineDiskPath o j).1.val+(affineDiskPath o j).2.val))=Fin.val := by
  funext j
  exact affineDisk_positions_sum o j

/-- The selected input-direction positions form a monotone path. -/
theorem affineDiskInputPosition_monotone {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Monotone (affineDiskInputPosition o) := by
  intro i j hij
  change (o.val.filter _).card≤(o.val.filter _).card
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
    lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hij⟩

theorem affineDiskRank_monotone {n m : ℕ} (o:AffineDiskStepOrder n m) :
    Monotone (affineDiskRank o) := by
  intro i j hij
  change (o.valᶜ.filter _).card≤(o.valᶜ.filter _).card
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
    lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hij⟩

/-- Actual output colors of an orbit selector: `none` uses the moving orbit,
while `some` uses a fixed color. The selector may come from any disk simplex. -/
def affineDiskOutputColor {n m r p : ℕ} [NeZero p] {F:Type*}
    (moving:ZMod p ↪ Fin r) (fixed:F→Fin r) (orbit:Fin (n+1)→Option F)
    (u:Fin (m+1)→ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ZMod p) :
    Fin (n+1)→Fin r := fun j=>match orbit j with
      | none => moving (u (affineDiskInputPosition o j)+t j)
      | some a => fixed a

/-- Once an output block has a moving color, its independent shift is forced.
This formula holds for every disk simplex and every orbit selector at once. -/
theorem affineDiskOutputColor_compatible {n m r p : ℕ} [NeZero p] {F:Type*}
    (moving:ZMod p ↪ Fin r) (fixed:F→Fin r)
    (hdisjoint:∀a c,fixed a≠moving c) (orbit:Fin (n+1)→Option F)
    (u:Fin (m+1)→ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ZMod p) :
    AffineDiskShiftCompatible u o (affineDiskOutputColor moving fixed orbit u o t) moving t := by
  intro j c hj
  cases ho:orbit j with
  | none =>
    have he : moving (u (affineDiskInputPosition o j)+t j)=moving c := by
      simpa only [affineDiskOutputColor,ho] using hj
    have hc := moving.injective he
    exact eq_sub_of_add_eq' hc
  | some a =>
    have he : fixed a=moving c := by simpa only [affineDiskOutputColor,ho] using hj
    exact False.elim (hdisjoint a c he)

end AsymptoticSierksma
