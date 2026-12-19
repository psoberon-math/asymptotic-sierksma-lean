module
public import AsymptoticSierksma.TriangularProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# The prime-power character product

The indices below are proved to enumerate actual nonzero binary characters,
or exactly one representative of each inverse pair at odd primes. Their
last-coordinate counts give the manuscript dimensions. The triangular
product is evaluated directly in a truncated coefficient algebra.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Characters normalized by their last nonzero coordinate. The last coefficient
is one of `1,…,m`, while all preceding coefficients are arbitrary. -/
abbrev CharacterIndex (p k m : ℕ) :=
  Σ i : Fin k, (Fin i.val → ZMod p) × Fin m

/-- The actual character vector encoded by the index. -/
def characterVector (p k m : ℕ) (a : CharacterIndex p k m) : Fin k → ZMod p :=
  fun j => if h : j.val < a.1.val then a.2.1 ⟨j.val,h⟩
    else if j = a.1 then (a.2.2.val+1 : ℕ) else 0

@[simp] theorem characterVector_lead (p k m : ℕ) (a : CharacterIndex p k m) :
    characterVector p k m a a.1 = (a.2.2.val+1 : ℕ) := by
  simp [characterVector]

theorem characterVector_above (p k m : ℕ) (a : CharacterIndex p k m)
    (j : Fin k) (hj : a.1 < j) : characterVector p k m a j = 0 := by
  have hne : j ≠ a.1 := by omega
  simp [characterVector, show ¬j.val<a.1.val by omega, hne]

theorem characterVector_lead_ne_zero (p k m : ℕ) [Fact p.Prime]
    (hm : m < p) (a : CharacterIndex p k m) : characterVector p k m a a.1 ≠ 0 := by
  rw [characterVector_lead, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := a.2.2.isLt; omega)

theorem characterVector_ne_zero (p k m : ℕ) [Fact p.Prime]
    (hm : m < p) (a : CharacterIndex p k m) : characterVector p k m a ≠ 0 := by
  intro h
  exact characterVector_lead_ne_zero p k m hm a (congrFun h a.1)

/-- Exactly `m*p^i` normalized characters have final coordinate `i`. -/
theorem character_lead_count (p k m : ℕ) [Fact p.Prime] (i : Fin k) :
    choiceMultiplicity (fun a : CharacterIndex p k m => a.1) i = m*p^i.val := by
  unfold choiceMultiplicity
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.sigmaSubtype (β := fun i : Fin k =>
    (Fin i.val → ZMod p) × Fin m) i)]
  simp [Fintype.card_prod, Nat.mul_comm]

/-- Repeating every character `q` times multiplies every coordinate count by `q`. -/
theorem repeated_character_lead_count (p k m q : ℕ) [Fact p.Prime] (i : Fin k) :
    choiceMultiplicity (fun a : Fin q × CharacterIndex p k m => a.2.1) i =
      q*(m*p^i.val) := by
  unfold choiceMultiplicity
  rw [← Fintype.card_subtype]
  let e : {a : Fin q × CharacterIndex p k m // a.2.1=i} ≃
      Fin q × {a : CharacterIndex p k m // a.1=i} :=
    { toFun := fun a => (a.1.1, ⟨a.1.2,a.2⟩)
      invFun := fun a => ⟨(a.1,a.2.1),a.2.2⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype]
  exact congrArg (q * ·) (character_lead_count p k m i)

/-- The scalar leading coefficient of the repeated normalized character product. -/
def characterLeadingUnit (p k m q : ℕ) [Fact p.Prime] : ZMod p :=
  ∏ a : Fin q × CharacterIndex p k m, characterVector p k m a.2 a.2.1

theorem characterLeadingUnit_ne_zero (p k m q : ℕ) [Fact p.Prime] (hm : m<p) :
    characterLeadingUnit p k m q ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => characterVector_lead_ne_zero p k m hm a.2)

/-- The actual repeated character product collapses under precisely the
coordinate dimension truncations. No algebraic independence is assumed. -/
theorem character_product_truncated (p k m q : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ (q*(m*p^i.val)+1)=0) :
    (∏ a : Fin q × CharacterIndex p k m,
      ∑ j, algebraMap (ZMod p) R (characterVector p k m a.2 j)*t j) =
      algebraMap (ZMod p) R (characterLeadingUnit p k m q) *
        ∏ j, t j ^ (q*(m*p^j.val)) := by
  have h := triangular_product_truncated
    (fun a : Fin q × CharacterIndex p k m => a.2.1)
    (fun a j => algebraMap (ZMod p) R (characterVector p k m a.2 j)) t
    (fun a j hj => by rw [characterVector_above p k m a.2 j hj, map_zero])
    (fun j => by rw [repeated_character_lead_count]; exact hnil j)
  simpa only [repeated_character_lead_count, characterLeadingUnit, map_prod] using h


/-- The final nonzero coordinate is intrinsic to a character. -/
theorem last_nonzero_coordinate {p k : ℕ} (c : Fin k → ZMod p) (hc : c ≠ 0) :
    ∃ i : Fin k, c i ≠ 0 ∧ ∀ j, i < j → c j = 0 := by
  classical
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hc
    funext i
    have hi : i ∉ s := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [s] using hi
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  intro j hj
  by_contra hcj
  have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
  have := Finset.le_max' s j hjmem
  omega

/-- A character with final coefficient in `1,…,m` has the advertised index. -/
theorem exists_characterIndex_of_last {p k m : ℕ} [Fact p.Prime]
    (c : Fin k → ZMod p) (i : Fin k) (hi : c i ≠ 0)
    (habove : ∀ j, i < j → c j=0) (hm : (c i).val ≤ m) :
    ∃ a : CharacterIndex p k m, characterVector p k m a = c := by
  have hv : 0 < (c i).val := ZMod.val_pos.mpr hi
  refine ⟨⟨i, (fun j => c ⟨j.val, by omega⟩), ⟨(c i).val-1,by omega⟩⟩, ?_⟩
  funext j
  dsimp [characterVector]
  split_ifs with hji hje
  · rfl
  · subst j
    rw [Nat.sub_add_cancel hv, ZMod.natCast_zmod_val]
  · symm
    apply habove j
    have hne : j.val ≠ i.val := fun h => hje (Fin.ext h)
    omega

/-- All nonzero characters occur in the full final-coefficient range. -/
theorem characterVector_surjective_nonzero (p k : ℕ) [Fact p.Prime]
    (c : Fin k → ZMod p) (hc : c≠0) :
    ∃ a : CharacterIndex p k (p-1), characterVector p k (p-1) a=c := by
  obtain ⟨i,hi,habove⟩ := last_nonzero_coordinate c hc
  exact exists_characterIndex_of_last c i hi habove (by have := (c i).val_lt; omega)

/-- Equal character vectors have equal final coordinates. -/
theorem characterVector_lead_eq {p k m : ℕ} [Fact p.Prime] (hm : m<p)
    (a b : CharacterIndex p k m) (h : characterVector p k m a=characterVector p k m b) :
    a.1=b.1 := by
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · have he := congrFun h b.1
    rw [characterVector_above p k m a b.1 hab] at he
    exact False.elim (characterVector_lead_ne_zero p k m hm b he.symm)
  · exact hab
  · have he := congrFun h a.1
    rw [characterVector_above p k m b a.1 hab] at he
    exact False.elim (characterVector_lead_ne_zero p k m hm a he)

/-- The indexing has no duplicates. -/
theorem characterVector_injective (p k m : ℕ) [Fact p.Prime] (hm : m<p) :
    Function.Injective (characterVector p k m) := by
  intro a b h
  have hl := characterVector_lead_eq hm a b h
  rcases a with ⟨i, f, r⟩
  rcases b with ⟨j, g, s⟩
  dsimp at hl
  subst j
  have hrs : r=s := by
    have he := congrArg ZMod.val (congrFun h i)
    simp only [characterVector, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    exact Fin.ext (by omega)
  have hfg : f=g := by
    funext t
    have he := congrFun h ⟨t.val,by omega⟩
    simpa [characterVector,t.isLt] using he
  subst g
  subst s
  rfl

/-- In odd characteristic every nonzero character has a representative or
its negative with last coefficient in `1,…,a`, for `p=2a+1`. -/
theorem odd_character_representative (a k : ℕ) [Fact (2*a+1).Prime]
    (c : Fin k → ZMod (2*a+1)) (hc : c≠0) :
    ∃ u : CharacterIndex (2*a+1) k a,
      characterVector (2*a+1) k a u=c ∨ characterVector (2*a+1) k a u = -c := by
  obtain ⟨i,hi,habove⟩ := last_nonzero_coordinate c hc
  by_cases hsmall : (c i).val ≤ a
  · obtain ⟨u,hu⟩ := exists_characterIndex_of_last c i hi habove hsmall
    exact ⟨u,Or.inl hu⟩
  · have hneg : (-c i).val ≤ a := by
      let : NeZero (c i) := ⟨hi⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega
    obtain ⟨u,hu⟩ := exists_characterIndex_of_last (-c) i (neg_ne_zero.mpr hi)
      (fun j hj => by change -c j=0; rw [habove j hj, neg_zero]) hneg
    exact ⟨u,Or.inr hu⟩


/-- The half-range contains no pair of opposite characters. -/
theorem odd_character_not_opposite (a k : ℕ) [Fact (2*a+1).Prime]
    (u v : CharacterIndex (2*a+1) k a) :
    characterVector (2*a+1) k a u ≠ -characterVector (2*a+1) k a v := by
  intro h
  have hl : u.1=v.1 := by
    rcases lt_trichotomy u.1 v.1 with huv | huv | huv
    · have he := congrFun h v.1
      rw [characterVector_above (2*a+1) k a u v.1 huv] at he
      exact False.elim (characterVector_lead_ne_zero (2*a+1) k a (by omega) v
        (neg_eq_zero.mp he.symm))
    · exact huv
    · have he := congrFun h u.1
      change characterVector (2*a+1) k a u u.1 =
        -characterVector (2*a+1) k a v u.1 at he
      rw [characterVector_above (2*a+1) k a v u.1 huv, neg_zero] at he
      exact False.elim (characterVector_lead_ne_zero (2*a+1) k a (by omega) u he)
  have hv : characterVector (2*a+1) k a v u.1 = (v.2.2.val+1:ℕ) := by
    rw [hl,characterVector_lead]
  have he := congrFun h u.1
  change characterVector (2*a+1) k a u u.1 = -characterVector (2*a+1) k a v u.1 at he
  rw [characterVector_lead,hv] at he
  have hz : (((u.2.2.val+1)+(v.2.2.val+1):ℕ) : ZMod (2*a+1))=0 := by
    push_cast at he ⊢
    linear_combination he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact (Nat.not_dvd_of_pos_of_lt (by omega)
    (by have := u.2.2.isLt; have := v.2.2.isLt; omega)) hd

/-- Exactly one selected character lies in each inverse pair. -/
theorem odd_character_representative_unique (a k : ℕ) [Fact (2*a+1).Prime]
    (c : Fin k → ZMod (2*a+1)) (hc : c≠0) :
    ∃! u : CharacterIndex (2*a+1) k a,
      characterVector (2*a+1) k a u=c ∨ characterVector (2*a+1) k a u = -c := by
  obtain ⟨u,hu⟩ := odd_character_representative a k c hc
  refine ⟨u,hu,?_⟩
  intro v hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact characterVector_injective (2*a+1) k a (by omega) (hv.trans hu.symm)
  · exact False.elim (odd_character_not_opposite a k v u (by rw [hv,hu]))
  · exact False.elim (odd_character_not_opposite a k u v (by rw [hu,hv]))
  · exact characterVector_injective (2*a+1) k a (by omega) (hv.trans hu.symm)

/-- At two, the selected index lists all nonzero characters exactly once. -/
theorem binary_character_representative_unique (k : ℕ)
    (c : Fin k → ZMod 2) (hc : c≠0) :
    ∃! u : CharacterIndex 2 k 1, characterVector 2 k 1 u=c := by
  obtain ⟨u,hu⟩ := characterVector_surjective_nonzero 2 k c hc
  refine ⟨u,hu,?_⟩
  intro v hv
  exact characterVector_injective 2 k 1 (by decide) (hv.trans hu.symm)

/-- At odd `p=2a+1`, the character factor count in coordinate `i` is
half the manuscript's real degree `n_i=(d+1)(p-1)p^i`. -/
theorem odd_character_coordinate_degree (a k d : ℕ) [Fact (2*a+1).Prime]
    (i : Fin k) :
    2 * choiceMultiplicity
      (fun u : Fin (d+1) × CharacterIndex (2*a+1) k a => u.2.1) i =
      (d+1)*((2*a+1)-1)*(2*a+1)^i.val := by
  rw [repeated_character_lead_count]
  simp only [Nat.add_sub_cancel]
  ring

/-- At two each sign character has degree one. -/
theorem binary_character_coordinate_degree (k d : ℕ) (i : Fin k) :
    choiceMultiplicity (fun u : Fin (d+1) × CharacterIndex 2 k 1 => u.2.1) i =
      (d+1)*2^i.val := by
  rw [repeated_character_lead_count]
  simp

/-- The surviving coefficient is a unit in every coefficient algebra. -/
theorem characterLeadingUnit_isUnit (p k m q : ℕ) [Fact p.Prime] (hm : m<p)
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    IsUnit (algebraMap (ZMod p) R (characterLeadingUnit p k m q)) :=
  (isUnit_iff_ne_zero.mpr (characterLeadingUnit_ne_zero p k m q hm)).map
    (algebraMap (ZMod p) R)


/-- The odd-prime character product, one factor per inverse pair and `d+1`
copies, has precisely its unit-coefficient top monomial after truncation. -/
theorem odd_character_product_truncated (a k d : ℕ) [Fact (2*a+1).Prime]
    {R : Type*} [CommRing R] [Algebra (ZMod (2*a+1)) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ ((d+1)*(a*(2*a+1)^i.val)+1)=0) :
    ∃ η : ZMod (2*a+1), η≠0 ∧
      (∏ u : Fin (d+1) × CharacterIndex (2*a+1) k a,
        ∑ j, algebraMap (ZMod (2*a+1)) R (characterVector (2*a+1) k a u.2 j)*t j) =
      algebraMap (ZMod (2*a+1)) R η * ∏ j, t j ^ ((d+1)*(a*(2*a+1)^j.val)) := by
  exact ⟨characterLeadingUnit (2*a+1) k a (d+1),
    characterLeadingUnit_ne_zero (2*a+1) k a (d+1) (by omega),
    character_product_truncated (2*a+1) k a (d+1) t hnil⟩

/-- At two all nonzero characters are sign characters and the coefficient
of the surviving monomial is one. -/
theorem binary_character_product_truncated (k d : ℕ)
    {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (t : Fin k → R)
    (hnil : ∀ i, t i ^ ((d+1)*2^i.val+1)=0) :
    (∏ u : Fin (d+1) × CharacterIndex 2 k 1,
      ∑ j, algebraMap (ZMod 2) R (characterVector 2 k 1 u.2 j)*t j) =
      ∏ j, t j ^ ((d+1)*2^j.val) := by
  have h := character_product_truncated 2 k 1 (d+1) t (by simpa using hnil)
  have hunit : characterLeadingUnit 2 k 1 (d+1)=1 := by
    unfold characterLeadingUnit
    apply Finset.prod_eq_one
    intro u hu
    rw [characterVector_lead]
    simp
  simpa [hunit] using h

end AsymptoticSierksma
