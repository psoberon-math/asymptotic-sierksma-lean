module
public import AsymptoticSierksma.PrimeTargetFree
public import AsymptoticSierksma.CarryNormalized
public import Mathlib.Order.Fin.Basic

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A nested list of n+1 nonempty finite sets of size at most n must repeat
at adjacent positions. This includes weakly monotone images of strict chains. -/
theorem monotone_finset_chain_adjacent_eq {A : Type*} (n : ℕ)
    (s : Fin (n+1) → Finset A) (hs : Monotone s)
    (hne : ∀ i, (s i).Nonempty) (hcard : ∀ i, (s i).card ≤ n) :
    ∃ j : Fin n, s j.castSucc = s j.succ := by
  classical
  by_contra h
  have hneq : ∀ j : Fin n, s j.castSucc ≠ s j.succ := by simpa using h
  have hstrict : StrictMono (fun i => (s i).card) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs (by exact Nat.le_of_lt j.castSucc_lt_succ), hneq j⟩)
  let f : Fin (n+1) → Fin n := fun i => ⟨(s i).card-1, by
    have hp := (hne i).card_pos
    have hb := hcard i
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    have hi := (hne i).card_pos
    have hj := (hne j).card_pos
    apply hstrict.injective
    change (s i).card-1=(s j).card-1 at he
    change (s i).card=(s j).card
    omega
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hh
  omega

/-- Every actual face in the join of p-color simplex boundaries has at
most card(B)*(p−1) vertices: one distinct vertex is missing from each block. -/
theorem prime_target_face_card_le (p : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (s : PrimeTargetFace p B) : s.val.card ≤ Fintype.card B * (p-1) := by
  classical
  let missing : B → ZMod p := fun b => Classical.choose (s.property.2 b)
  have hm (b : B) : (b,missing b) ∉ s.val := Classical.choose_spec (s.property.2 b)
  let g : Finset (B × ZMod p) := Finset.univ.image (fun b => (b,missing b))
  have hg : g.card=Fintype.card B := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro b c he
      exact congrArg Prod.fst he
  have hd : Disjoint s.val g := by
    apply Finset.disjoint_left.mpr
    intro bc hb hg'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg'
    exact hm b hb
  have hc := Finset.card_le_univ (s.val ∪ g)
  rw [Finset.card_union_of_disjoint hd,hg,Fintype.card_prod,ZMod.card] at hc
  have hp : p=(p-1)+1 := by have := NeZero.pos p; omega
  have hm := congrArg (Fintype.card B * ·) hp
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [hm] at hc
  omega

/-- The actual counted target dimension forces adjacent equal image faces. -/
theorem prime_target_chain_adjacent_eq (p : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (s : Fin (Fintype.card B*(p-1)+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    ∃ j : Fin (Fintype.card B*(p-1)), s j.castSucc = s j.succ := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq (Fintype.card B*(p-1))
    (fun i => (s i).val) hs (fun i => (s i).property.1)
    (fun i => prime_target_face_card_le p B (s i))
  exact ⟨j,Subtype.ext hj⟩

/-- On a nested target-face list in top source degree, every label carry
cup coefficient vanishes, with the target dimension proved by finite counting. -/
theorem prime_target_chain_carry_eq_zero (p k : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (hdim : 2*k=Fintype.card B*(p-1))
    (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq (2*k)
    (fun i => (s i).val) hs (fun i => (s i).property.1)
    (fun i => by rw [hdim]; exact prime_target_face_card_le p B (s i))
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

/-- For d+1 actual target blocks the bound is exactly (d+1)*(p−1). -/
theorem prime_target_blocks_carry_eq_zero (p d k : ℕ) [NeZero p]
    (hdim : 2*k=(d+1)*(p-1))
    (label : PrimeTargetFace p (Fin (d+1)) → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p (Fin (d+1)))
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  exact prime_target_chain_carry_eq_zero p k (Fin (d+1)) (by simpa using hdim) label s hs

/-- In odd characteristic the source degree is determined entirely by the
actual numbers of blocks and colors; no target-dimension premise is needed. -/
theorem prime_target_carry_eq_zero (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (B : Type*) [Fintype B] (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*(Fintype.card B*((p-1)/2))+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p (Fintype.card B*((p-1)/2)) (fun i => label (s i)) = 0 := by
  have hodd : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p-1=2*((p-1)/2) := by omega
  apply prime_target_chain_carry_eq_zero p _ B _ label s hs
  calc
    2*(Fintype.card B*((p-1)/2)) = Fintype.card B*(2*((p-1)/2)) := by ring
    _ = Fintype.card B*(p-1) := by rw [← ha]

end AsymptoticSierksma
