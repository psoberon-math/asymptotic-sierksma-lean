module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# A finite polygon target for the actual complex circle

The scaled exponential has period `p`. The open star at a residue consists
of real lifts at distance less than one from an integer lift of that residue.
These stars cover the circle and every common intersection involves at most
two consecutive vertices. Their nerve therefore maps to the explicit cycle
complex, with the standard character giving exactly label translation.
-/

noncomputable section
open scoped BigOperators
open Set
namespace AsymptoticSierksma

def polygonCoverMap (p : ℕ) (t : ℝ) : Circle :=
  AddCircle.toCircle (t : AddCircle (p:ℝ))

theorem polygonCoverMap_add (p : ℕ) (s t : ℝ) :
    polygonCoverMap p (s+t)=polygonCoverMap p s*polygonCoverMap p t :=
  AddCircle.toCircle_add (s:AddCircle (p:ℝ)) (t:AddCircle (p:ℝ))

theorem polygonCoverMap_eq_iff (p : ℕ) [NeZero p] (s t : ℝ) :
    polygonCoverMap p s=polygonCoverMap p t ↔ ∃ n:ℤ, t=s+n*p := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  rw [polygonCoverMap,polygonCoverMap,(AddCircle.injective_toCircle hp).eq_iff,
    QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by linarith⟩

theorem isOpenMap_polygonCoverMap (p : ℕ) [NeZero p] : IsOpenMap (polygonCoverMap p) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  have he : polygonCoverMap p = (AddCircle.homeomorphCircle hp) ∘
      ((↑):ℝ→AddCircle (p:ℝ)) := by
    funext t
    exact (AddCircle.homeomorphCircle_apply hp _).symm
  rw [he]
  exact (AddCircle.homeomorphCircle hp).isOpenMap.comp QuotientAddGroup.isOpenMap_coe

theorem polygonCoverMap_surjective (p : ℕ) [NeZero p] :
    Function.Surjective (polygonCoverMap p) := by
  have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
  intro z
  obtain ⟨q,hq⟩ := (AddCircle.homeomorphCircle hp).surjective z
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨t,?_⟩
  rw [polygonCoverMap,ht,←AddCircle.homeomorphCircle_apply hp,hq]

def polygonStar (p : ℕ) [NeZero p] (i : ZMod p) : Set Circle :=
  ⋃ m : ℤ, ⋃ (_ : (m:ZMod p)=i),
    polygonCoverMap p '' Ioo ((m:ℝ)-1) ((m:ℝ)+1)

theorem mem_polygonStar_iff (p : ℕ) [NeZero p] (i : ZMod p) (z : Circle) :
    z∈polygonStar p i ↔ ∃ m:ℤ, ∃ t:ℝ,
      (m:ZMod p)=i ∧ |t-m|<1 ∧ polygonCoverMap p t=z := by
  simp only [polygonStar,Set.mem_iUnion,Set.mem_image,Set.mem_Ioo,abs_lt]
  constructor
  · rintro ⟨m,hm,t,ht,he⟩
    exact ⟨m,t,hm,by constructor <;> linarith [ht.1,ht.2],he⟩
  · rintro ⟨m,t,hm,ht,he⟩
    exact ⟨m,hm,t,by constructor <;> linarith [ht.1,ht.2],he⟩

theorem isOpen_polygonStar (p : ℕ) [NeZero p] (i : ZMod p) :
    IsOpen (polygonStar p i) :=
  isOpen_iUnion fun _=>isOpen_iUnion fun _=>(isOpenMap_polygonCoverMap p) _ isOpen_Ioo

/-- A fixed real lift identifies every containing star with a nearby integer. -/
theorem mem_polygonStar_coverMap_iff (p : ℕ) [NeZero p] (i : ZMod p) (t : ℝ) :
    polygonCoverMap p t∈polygonStar p i ↔
      ∃ m:ℤ, (m:ZMod p)=i ∧ |t-m|<1 := by
  rw [mem_polygonStar_iff]
  constructor
  · rintro ⟨m,s,hm,hs,he⟩
    obtain ⟨n,hn⟩ := (polygonCoverMap_eq_iff p s t).mp he
    refine ⟨m+n*p,?_,?_⟩
    · simpa using hm
    · convert hs using 1
      push_cast
      congr 1
      linarith
  · rintro ⟨m,hm,ht⟩
    exact ⟨m,t,hm,ht,rfl⟩

theorem polygonStar_covers (p : ℕ) [NeZero p] (z : Circle) :
    ∃ i:ZMod p, z∈polygonStar p i := by
  obtain ⟨t,rfl⟩ := polygonCoverMap_surjective p z
  refine ⟨(⌊t⌋:ℤ),(mem_polygonStar_coverMap_iff p _ t).mpr ⟨⌊t⌋,rfl,?_⟩⟩
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]

theorem polygonStars_cover (p : ℕ) [NeZero p] :
    (⋃ i:ZMod p,polygonStar p i)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨i,hi⟩ := polygonStar_covers p z
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

/-- An open interval of length two contains at most the two consecutive integers
straddling its center. -/
theorem integer_near_real (t : ℝ) (m : ℤ) (hm : |t-m|<1) :
    m=⌊t⌋ ∨ m=⌊t⌋+1 := by
  rw [abs_lt] at hm
  have hlo : (⌊t⌋:ℝ)-1 < m := by linarith [Int.floor_le t]
  have hhi : (m:ℝ)<(⌊t⌋:ℝ)+2 := by linarith [Int.lt_floor_add_one t]
  have hlo' : ⌊t⌋-1<m := by exact_mod_cast hlo
  have hhi' : m<⌊t⌋+2 := by exact_mod_cast hhi
  omega

theorem polygonStar_common_indices (p : ℕ) [NeZero p] (z : Circle) :
    ∃ i:ZMod p, ∀ j:ZMod p, z∈polygonStar p j → j=i ∨ j=i+1 := by
  obtain ⟨t,rfl⟩ := polygonCoverMap_surjective p z
  refine ⟨(⌊t⌋:ℤ),?_⟩
  intro j hj
  obtain ⟨m,hm,hnear⟩ := (mem_polygonStar_coverMap_iff p j t).mp hj
  rcases integer_near_real t m hnear with h|h
  · left; simpa only [h] using hm.symm
  · right; simpa only [h,Int.cast_add,Int.cast_one] using hm.symm

/-- The finite cycle complex has just vertices and consecutive edges. -/
def polygonComplex (p : ℕ) [NeZero p] : PreAbstractSimplicialComplex (ZMod p) where
  faces := {s | s.Nonempty ∧ ∃ i:ZMod p, s⊆{i,i+1}}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    obtain ⟨i,hi⟩ := hs.2
    exact ⟨ht,i,hts.trans hi⟩

theorem polygonComplex_card_le (p : ℕ) [NeZero p] (s : Finset (ZMod p))
    (hs : s∈polygonComplex p) : s.card≤2 := by
  obtain ⟨i,hi⟩ := hs.2
  exact (Finset.card_le_card hi).trans Finset.card_le_two

theorem polygonComplex_face_of_common_star (p : ℕ) [NeZero p]
    (s : Finset (ZMod p)) (hs : s.Nonempty) (z : Circle)
    (hz : ∀ i∈s,z∈polygonStar p i) : s∈polygonComplex p := by
  classical
  obtain ⟨i,hi⟩ := polygonStar_common_indices p z
  refine ⟨hs,i,?_⟩
  intro j hj
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hi j (hz j hj)

theorem polygonCoverMap_int (p : ℕ) [NeZero p] (m : ℤ) :
    polygonCoverMap p m=ZMod.toCircle (m:ZMod p) := by
  apply Circle.ext
  rw [polygonCoverMap,AddCircle.toCircle_apply_mk,Circle.coe_exp,ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- Translation of integer labels is exactly standard circle rotation. -/
theorem polygonStar_rotate (p : ℕ) [NeZero p] (j i : ZMod p) (z : Circle)
    (hz : z∈polygonStar p i) :
    ZMod.toCircle j*z∈polygonStar p (j+i) := by
  obtain ⟨m,t,hm,ht,rfl⟩ := (mem_polygonStar_iff p i z).mp hz
  apply (mem_polygonStar_iff p _ _).mpr
  refine ⟨(j.val:ℤ)+m,(j.val:ℝ)+t,?_,?_,?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val,hm]
  · convert ht using 1
    push_cast
    congr 1
    ring
  · rw [polygonCoverMap_add]
    congr 1
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using polygonCoverMap_int p (j.val:ℤ)

theorem polygonStar_rotate_iff (p : ℕ) [NeZero p] (j i : ZMod p) (z : Circle) :
    ZMod.toCircle j*z∈polygonStar p (j+i) ↔ z∈polygonStar p i := by
  constructor
  · intro h
    have he := polygonStar_rotate p (-j) (j+i) (ZMod.toCircle j*z) h
    simpa only [neg_add_cancel_left,←mul_assoc,←AddChar.map_add_eq_mul,
      neg_add_cancel,AddChar.map_zero_eq_one,one_mul] using he
  · exact polygonStar_rotate p j i z

theorem polygonComplex_translate (p : ℕ) [NeZero p] (s : Finset (ZMod p))
    (hs : s∈polygonComplex p) (j : ZMod p) :
    s.image (fun i=>j+i)∈polygonComplex p := by
  classical
  obtain ⟨hne,i,hi⟩ := hs
  refine ⟨Finset.image_nonempty.mpr hne,j+i,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_insert.mp (hi hy) with h|h
  · subst y; simp
  · have he : y=i+1 := Finset.mem_singleton.mp h
    subst y; simp [add_assoc]

/-- No nontrivial odd-prime rotation fixes a vertex or edge of the cycle. -/
theorem polygonComplex_face_free (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (s : Finset (ZMod p)) (hs : s∈polygonComplex p) (j : ZMod p)
    (hfix : s.image (fun i=>j+i)=s) : j=0 := by
  classical
  have hcardpos : 0<s.card := hs.1.card_pos
  have hcardle := polygonComplex_card_le p s hs
  have hcardlt : s.card<p := by omega
  have hcard : (s.card:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hcardpos hcardlt
  have hsum := congrArg (fun t:Finset (ZMod p)=>∑ x∈t,x) hfix
  rw [Finset.sum_image] at hsum
  · change s.sum (fun x=>j+x)=s.sum (fun x=>x) at hsum
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
    have hzero : (s.card:ZMod p)*j=0 := add_right_cancel (hsum.trans (zero_add _).symm)
    exact (mul_eq_zero.mp hzero).resolve_left hcard
  · intro x hx y hy hxy
    exact add_left_cancel hxy

/-- Inverse character labels also land in the same polygon cycle: reflection
reverses each consecutive edge. -/
theorem polygonComplex_face_of_common_neg_star (p : ℕ) [NeZero p]
    (s : Finset (ZMod p)) (hs : s.Nonempty) (z : Circle)
    (hz : ∀ i∈s,z∈polygonStar p (-i)) : s∈polygonComplex p := by
  classical
  obtain ⟨i,hi⟩ := polygonStar_common_indices p z
  refine ⟨hs,-i-1,?_⟩
  intro c hc
  apply Finset.mem_insert.mpr
  rcases hi (-c) (hz c hc) with h|h
  · right
    apply Finset.mem_singleton.mpr
    linear_combination -h
  · left
    linear_combination -h
end AsymptoticSierksma
