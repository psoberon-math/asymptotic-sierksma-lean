module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! Exact finite counting of independent position shifts. Constraints are
imposed only at positions belonging to the chosen moving color orbits; no
triangulation of the fixed-direction disk enters this count. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- The actual set of independent shifts with prescribed values on a set of positions. -/
def prescribedShifts {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun t => ∀i∈s,t i=v i)

/-- Prescribed shifts are freely chosen at precisely the remaining positions. -/
def prescribedShiftsEquiv {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) :
    {t : I → C // ∀i∈s,t i=v i} ≃ ({i : I // i∉s} → C) := by
  classical
  refine {
    toFun := fun t i => t.val i.val
    invFun := fun q => ⟨fun i => if h : i∈s then v i else q ⟨i,h⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i hi
    simp only [dite_eq_left hi]
  · intro t
    apply Subtype.ext
    funext i
    by_cases hi:i∈s
    · simp only [dite_eq_left hi,t.property i hi]
    · simp only [dite_eq_right hi]
  · intro q
    funext i
    simp only [dite_eq_right i.property]

theorem card_prescribedShifts {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) :
    (prescribedShifts s v).card=Fintype.card C^(Fintype.card I-s.card) := by
  classical
  rw [← Fintype.card_coe]
  calc
    _ = Fintype.card {t:I→C // ∀i∈s,t i=v i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun t=>by simp [prescribedShifts])
    _ = Fintype.card ({i:I // i∉s}→C) := Fintype.card_congr (prescribedShiftsEquiv s v)
    _ = _ := by simp [Fintype.card_subtype_compl]

/-- Every additional prescribed output position removes one independent
p-valued shift, including when a disk vertex or an input color is repeated. -/
theorem card_prescribedShifts_le (p n m : ℕ) [NeZero p]
    (s : Finset (Fin (n+1))) (v : Fin (n+1)→ZMod p) (hs:m+1≤s.card) :
    (prescribedShifts s v).card≤p^(n-m) := by
  rw [card_prescribedShifts]
  simp only [Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (NeZero.pos p) (by omega)

/-- An injective assignment of the p moving colors to r partition blocks
has exactly p! choose(r,p) possibilities. -/
theorem card_movingColorAssignments (p r : ℕ) :
    Fintype.card (Fin p ↪ Fin r)=p.factorial*r.choose p := by
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]

/-- Uniform block-size bounds force every chosen p-block family to occupy
at least (p−1)(d+1)+1 actual labeled positions. -/
theorem card_selectedPositions_ge (r p d : ℕ) (hp : 1≤p) (hpr : p≤r)
    (part : Fin ((r-1)*(d+1)+1)→Fin r) (selected : Finset (Fin r))
    (hselected : selected.card=p)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤d+1) :
    (p-1)*(d+1)+1≤(Finset.univ.filter (fun i=>part i∈selected)).card := by
  classical
  let bad := Finset.univ.filter (fun i=>part i∉selected)
  have hbad : bad=(Finset.univ\selected).biUnion
      (fun c=>Finset.univ.filter (fun i=>part i=c)) := by
    ext i
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,
      Finset.mem_sdiff]
    aesop
  have hb : bad.card≤(r-p)*(d+1) := by
    rw [hbad]
    have h := Finset.card_biUnion_le_card_mul (Finset.univ\selected)
      (fun c=>Finset.univ.filter (fun i=>part i=c)) (d+1) (fun c _=>hpart c)
    simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ selected),
      Finset.card_univ,Fintype.card_fin,hselected] using h
  have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i=>part i∈selected)
  change _+bad.card=_ at hsum
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  have harith : (r-1)*(d+1)=(p-1)*(d+1)+(r-p)*(d+1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- For an actual injection of moving colors, its image contains exactly p blocks. -/
theorem card_movingPositions_ge (r p d : ℕ) (hp : 1≤p) (hpr : p≤r)
    (part : Fin ((r-1)*(d+1)+1)→Fin r) (assignment : Fin p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤d+1) :
    (p-1)*(d+1)+1≤
      (Finset.univ.filter (fun i=>part i∈Finset.univ.map assignment)).card := by
  apply card_selectedPositions_ge r p d hp hpr part _ _ hpart
  simp

/-- A finite union bound over words and combinatorial witnesses. All disk
simplices may use the same witness: only its fixed output constraints are counted. -/
theorem affineDiskShift_incidence_bound (p n m : ℕ) [NeZero p]
    {W J : Type*} [Fintype W] [Fintype J]
    (good : (Fin (n+1)→ZMod p)→W→Prop)
    (s : W→J→Finset (Fin (n+1))) (v : W→J→Fin (n+1)→ZMod p)
    (hs : ∀w j,m+1≤(s w j).card)
    (hcover : ∀t w,good t w→∃j,t∈prescribedShifts (s w j) (v w j)) :
    (∑t,(Finset.univ.filter (fun w=>good t w)).card)≤
      Fintype.card W*Fintype.card J*p^(n-m) := by
  classical
  have hswap : (∑t,(Finset.univ.filter (fun w=>good t w)).card)=
      ∑w,(Finset.univ.filter (fun t=>good t w)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc
    _ ≤ ∑w,Fintype.card J*p^(n-m) := by
      apply Finset.sum_le_sum
      intro w _
      calc
        _ ≤ (Finset.univ.biUnion (fun j=>prescribedShifts (s w j) (v w j))).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨j,hj⟩ := hcover t w (Finset.mem_filter.mp ht).2
          exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
        _ ≤ _ := by
          simpa only [Finset.card_univ] using Finset.card_biUnion_le_card_mul
            Finset.univ (fun j=>prescribedShifts (s w j) (v w j)) (p^(n-m))
            (fun j _=>card_prescribedShifts_le p n m (s w j) (v w j) (hs w j))
    _ = _ := by simp;ring

/-- The exact finite cancellation behind the affine disk estimate. The lower
support bound must be supplied by the relative cyclic cochain construction. -/
theorem affineDiskShift_count_of_support (p n m B : ℕ) [NeZero p] (hmn:m≤n)
    {W J : Type*} [Fintype W] [Fintype J]
    (hW:Fintype.card W=p^m) (hJ:Fintype.card J=p*B)
    (good : (Fin (n+1)→ZMod p)→W→Prop)
    (s : W→J→Finset (Fin (n+1))) (v : W→J→Fin (n+1)→ZMod p)
    (hs : ∀w j,m+1≤(s w j).card)
    (hcover : ∀t w,good t w→∃j,t∈prescribedShifts (s w j) (v w j))
    (hsupport : ∀t,p^m≤4^m*(Finset.univ.filter (fun w=>good t w)).card) :
    p^m≤4^m*B := by
  classical
  have hlower := Finset.sum_le_sum (s:=Finset.univ) (fun t _=>hsupport t)
  have hupper := affineDiskShift_incidence_bound p n m good s v hs hcover
  simp only [hW,hJ] at hupper
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,smul_eq_mul,← Finset.mul_sum] at hlower
  have hpow : p^m*p^(n-m)=p^n := by
    rw [← pow_add,Nat.add_sub_of_le hmn]
  have hbound : p^(n+1)*p^m≤p^(n+1)*(4^m*B) := calc
    _ ≤ 4^m*(∑t,(Finset.univ.filter (fun w=>good t w)).card) := hlower
    _ ≤ 4^m*(p^m*(p*B)*p^(n-m)) := Nat.mul_le_mul_left _ hupper
    _ = (p^m*p^(n-m))*p*(4^m*B) := by ring
    _ = _ := by rw [hpow,pow_succ]
  exact Nat.le_of_mul_le_mul_left hbound (Nat.pow_pos (NeZero.pos p))

end AsymptoticSierksma
