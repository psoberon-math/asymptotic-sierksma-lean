module

public import AsymptoticSierksma.CharacterComponentCover
public import AsymptoticSierksma.PrimeSourceAction
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Piecewise

@[expose] public section

/-!
# Actual binary character charts and their two-point targets

Real Fourier coefficients of the actual geometric test map define invariant
nonzero charts. Their positive and negative sign opens form a combined cover
of the entire zero-free realization. The normalized maps land in a genuine
two-point discrete target, and each common star contains just one label.
The chart cover follows from proved Fourier inversion, without an additional
representation decomposition hypothesis.
-/

noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def binaryScalarSign (c : ZMod 2) : ℝ := (-1)^c.val

@[simp] theorem binaryScalarSign_zero : binaryScalarSign 0=1 := by
  simp [binaryScalarSign]
@[simp] theorem binaryScalarSign_one : binaryScalarSign 1= -1 := by
  norm_num [binaryScalarSign,ZMod.val_one]

theorem binaryScalarSign_add (c d : ZMod 2) :
    binaryScalarSign (c+d)=binaryScalarSign c*binaryScalarSign d := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  change Complex.ofReal ((-1:ℝ)^(c+d).val)=
    Complex.ofReal ((-1:ℝ)^c.val)*Complex.ofReal ((-1:ℝ)^d.val)
  rw [←stdAddChar_two,←stdAddChar_two,←stdAddChar_two]
  exact AddChar.map_add_eq_mul _ _ _

theorem binaryScalarSign_sq (c : ZMod 2) : binaryScalarSign c*binaryScalarSign c=1 := by
  rw [←binaryScalarSign_add]
  have hc : c+c=0 := by simpa only [ZMod.neg_eq_self_mod_two] using neg_add_cancel c
  rw [hc,binaryScalarSign_zero]

theorem binaryScalarSign_ne_zero (c : ZMod 2) : binaryScalarSign c≠0 := by
  intro h
  have he := binaryScalarSign_sq c
  rw [h,zero_mul] at he
  norm_num at he

@[fun_prop] theorem continuous_binaryFourier (k : ℕ) (c : Fin k→ZMod 2) :
    Continuous (binaryFourier k c) := by
  unfold binaryFourier
  fun_prop

theorem characterProjection_two_eq_binaryFourier (k : ℕ) (c : Fin k→ZMod 2)
    (g : (Fin k→ZMod 2)→ℝ) :
    characterProjection 2 (vectorLinearCharacter 2 k c) g=(binaryFourier k c g:ℂ) := by
  rw [characterProjection_eq_fourier]
  have hc : -c=c := funext fun i=>ZMod.neg_eq_self_mod_two (c i)
  rw [hc,binaryFourier_coe]

theorem binaryFourier_translate (k : ℕ) (c t : Fin k→ZMod 2)
    (g : (Fin k→ZMod 2)→ℝ) :
    binaryFourier k c (fun x=>g (x-t))=
      binaryScalarSign (vectorLinearCharacter 2 k c t)*binaryFourier k c g := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,←characterProjection_two_eq_binaryFourier,
    ←characterProjection_two_eq_binaryFourier,characterProjection_translate]
  congr 1
  rw [ZMod.neg_eq_self_mod_two]
  exact stdAddChar_two _

variable (k : ℕ) (I D : Type*) [Fintype I] [Nonempty I]

def binarySignCharacter (j : Option D×CharacterIndex 2 k 1) :
    (Fin k→ZMod 2)→+ZMod 2 :=
  vectorLinearCharacter 2 k (characterVector 2 k 1 j.2)

def binaryGeometricCharacterComponent (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (z : DeletedJoin I (Fin k→ZMod 2)) : ℝ :=
  binaryFourier k (characterVector 2 k 1 j.2)
    (fun x=>geometricTestMap I (Fin k→ZMod 2) D f z x j.1)

theorem continuous_binaryGeometricCharacterComponent (f : RealSimplex I→D→ℝ)
    (hf : Continuous f) (j : Option D×CharacterIndex 2 k 1) :
    Continuous (binaryGeometricCharacterComponent k I D f j) := by
  apply (continuous_binaryFourier k _).comp
  apply continuous_pi
  intro x
  exact (continuous_apply j.1).comp ((continuous_apply x).comp
    (continuous_geometricTestMap I (Fin k→ZMod 2) D f hf))

theorem binaryGeometricCharacterComponent_translate (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (t : Fin k→ZMod 2)
    (z : DeletedJoin I (Fin k→ZMod 2)) :
    binaryGeometricCharacterComponent k I D f j
      (permuteDeletedJoin I (Fin k→ZMod 2) (Equiv.addRight t) z)=
    binaryScalarSign (binarySignCharacter k D j t)*
      binaryGeometricCharacterComponent k I D f j z := by
  unfold binaryGeometricCharacterComponent
  rw [geometricTestMap_permute]
  simpa only [Equiv.addRight_symm_apply,←sub_eq_add_neg,binarySignCharacter] using
    binaryFourier_translate k (characterVector 2 k 1 j.2) t
      (fun x=>geometricTestMap I (Fin k→ZMod 2) D f z x j.1)

theorem exists_binary_geometricCharacterComponent_ne_zero
    (f : RealSimplex I→D→ℝ) (z : DeletedJoin I (Fin k→ZMod 2))
    (hz : geometricTestMap I (Fin k→ZMod 2) D f z≠0) :
    ∃j : Option D×CharacterIndex 2 k 1,binaryGeometricCharacterComponent k I D f j z≠0 := by
  obtain ⟨j,hj⟩ := exists_nonzero_testMap_block I (Fin k→ZMod 2) D f z hz
  obtain ⟨u,hu⟩ := exists_binary_characterIndex_fourier_ne_zero k
    (fun x=>geometricTestMap I (Fin k→ZMod 2) D f z x j)
    (geometricTestMap_sum_zero I (Fin k→ZMod 2) D f z j) hj
  exact ⟨(j,u),hu⟩

def binaryCharacterOpen (f : RealSimplex I→D→ℝ) (j : Option D×CharacterIndex 2 k 1) :
    Set {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z} :=
  {z | binaryGeometricCharacterComponent k I D f j z.val≠0}

theorem isOpen_binaryCharacterOpen (f : RealSimplex I→D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex 2 k 1) : IsOpen (binaryCharacterOpen k I D f j) :=
  isOpen_ne_fun ((continuous_binaryGeometricCharacterComponent k I D f hf j).comp
    continuous_subtype_val) continuous_const

theorem binaryCharacterOpens_cover (f : RealSimplex I→D→ℝ) :
    (⋃j,binaryCharacterOpen k I D f j)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨j,hj⟩ := exists_binary_geometricCharacterComponent_ne_zero k I D f z.val
    (testMap_ne_zero_on_zeroFreeRealization I (Fin k→ZMod 2) f z.property)
  exact Set.mem_iUnion.mpr ⟨j,hj⟩

theorem binaryGeometricCharacterComponent_smul (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (g : Multiplicative (Fin k→ZMod 2))
    (z : {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z}) :
    binaryGeometricCharacterComponent k I D f j (g•z).val=
      binaryScalarSign (binarySignCharacter k D j g.toAdd)*
        binaryGeometricCharacterComponent k I D f j z.val := by
  change binaryGeometricCharacterComponent k I D f j
    (permuteDeletedJoin I (Fin k→ZMod 2) (colorTranslationPerm _ g.toAdd) z.val)=_
  have he : colorTranslationPerm (Fin k→ZMod 2) g.toAdd=Equiv.addRight g.toAdd := by
    ext c
    exact add_comm _ _
  rw [he]
  exact binaryGeometricCharacterComponent_translate k I D f j g.toAdd z.val

theorem binaryCharacterOpen_smul_iff (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (g : Multiplicative (Fin k→ZMod 2))
    (z : {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z}) :
    g•z∈binaryCharacterOpen k I D f j ↔ z∈binaryCharacterOpen k I D f j := by
  change binaryGeometricCharacterComponent k I D f j (g•z).val≠0 ↔ _
  rw [binaryGeometricCharacterComponent_smul,mul_ne_zero_iff]
  exact and_iff_right (binaryScalarSign_ne_zero _)

/-- The two genuine sign stars on the whole compact zero-free realization. -/
def binaryCharacterSignOpen (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (c : ZMod 2) :
    Set {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z} :=
  {z | 0<binaryScalarSign c*binaryGeometricCharacterComponent k I D f j z.val}

theorem isOpen_binaryCharacterSignOpen (f : RealSimplex I→D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex 2 k 1) (c : ZMod 2) :
    IsOpen (binaryCharacterSignOpen k I D f j c) :=
  isOpen_lt continuous_const (continuous_const.mul
    ((continuous_binaryGeometricCharacterComponent k I D f hf j).comp continuous_subtype_val))

theorem binaryCharacterSignOpens_cover (f : RealSimplex I→D→ℝ) :
    (⋃jc : (Option D×CharacterIndex 2 k 1)×ZMod 2,
      binaryCharacterSignOpen k I D f jc.1 jc.2)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨j,hj⟩ := exists_binary_geometricCharacterComponent_ne_zero k I D f z.val
    (testMap_ne_zero_on_zeroFreeRealization I (Fin k→ZMod 2) f z.property)
  rcases lt_or_gt_of_ne hj with hneg|hpos
  · refine Set.mem_iUnion.mpr ⟨(j,1),?_⟩
    change 0<binaryScalarSign 1*_
    simpa only [binaryScalarSign_one,neg_one_mul,neg_pos] using hneg
  · refine Set.mem_iUnion.mpr ⟨(j,0),?_⟩
    change 0<binaryScalarSign 0*_
    simpa only [binaryScalarSign_zero,one_mul] using hpos

theorem binaryCharacterSignOpen_smul (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (c : ZMod 2)
    (g : Multiplicative (Fin k→ZMod 2))
    (z : {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z})
    (hz : z∈binaryCharacterSignOpen k I D f j c) :
    g•z∈binaryCharacterSignOpen k I D f j (c+binarySignCharacter k D j g.toAdd) := by
  change 0<binaryScalarSign _*_
  rw [binaryGeometricCharacterComponent_smul,binaryScalarSign_add]
  have he (s r t:ℝ) (hs:s*s=1) : (r*s)*(s*t)=r*t := by
    calc
      (r*s)*(s*t)=r*(s*s)*t := by ring
      _=r*t := by rw [hs,mul_one]
  rw [he _ _ _ (binaryScalarSign_sq _)]
  exact hz

/-- A nonzero real coordinate lies in a unique one of the two sign stars. -/
theorem binaryScalarSign_label_unique (r:ℝ) (c d:ZMod 2)
    (hc:0<binaryScalarSign c*r) (hd:0<binaryScalarSign d*r) : c=d := by
  have htwo (x:ZMod 2) : x=0 ∨ x=1 := by
    have hx := ZMod.val_lt x
    have hv : x.val=0 ∨ x.val=1 := by omega
    rcases hv with h|h
    · exact Or.inl ((ZMod.val_eq_zero x).mp h)
    · right
      apply ZMod.val_injective 2
      simpa only [ZMod.val_one] using h
  have hc2 := htwo c
  have hd2 := htwo d
  rcases hc2 with rfl|rfl <;> rcases hd2 with rfl|rfl
  · rfl
  · simp only [binaryScalarSign_zero,one_mul] at hc
    simp only [binaryScalarSign_one,neg_one_mul] at hd
    linarith
  · simp only [binaryScalarSign_zero,one_mul] at hd
    simp only [binaryScalarSign_one,neg_one_mul] at hc
    linarith
  · rfl

/-- The genuine zero-dimensional target has exactly singleton faces. -/
def binarySignComplex : PreAbstractSimplicialComplex (ZMod 2) where
  faces := {s | s.Nonempty ∧ s.card≤1}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    exact ⟨ht,(Finset.card_le_card hts).trans hs.2⟩

theorem binarySignComplex_card_le (s:Finset (ZMod 2)) (hs:s∈binarySignComplex) :
    s.card≤1 := hs.2

theorem binarySignComplex_face_of_common_sign (s:Finset (ZMod 2))
    (hs:s.Nonempty) (r:ℝ) (hr:∀c∈s,0<binaryScalarSign c*r) : s∈binarySignComplex := by
  refine ⟨hs,Finset.card_le_one.mpr ?_⟩
  intro c hc d hd
  exact binaryScalarSign_label_unique r c d (hr c hc) (hr d hd)

theorem binarySignComplex_face_of_common_star (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (s : Finset (ZMod 2)) (hs : s.Nonempty)
    (z : {z : DeletedJoin I (Fin k→ZMod 2) //InZeroFreeRealization I (Fin k→ZMod 2) f z})
    (hz : ∀c∈s,z∈binaryCharacterSignOpen k I D f j c) : s∈binarySignComplex :=
  binarySignComplex_face_of_common_sign s hs (binaryGeometricCharacterComponent k I D f j z.val) hz

theorem binarySignComplex_translate (s:Finset (ZMod 2)) (hs:s∈binarySignComplex) (c:ZMod 2) :
    s.image (fun x=>c+x)∈binarySignComplex :=
  ⟨Finset.image_nonempty.mpr hs.1,Finset.card_image_le.trans hs.2⟩

theorem binarySignComplex_face_free (s:Finset (ZMod 2)) (hs:s∈binarySignComplex) (c:ZMod 2)
    (hfix:s.image (fun x=>c+x)=s) : c=0 := by
  obtain ⟨x,hx⟩ := hs.1
  have hcx : c+x∈s := hfix ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have he := Finset.card_le_one.mp hs.2 x hx (c+x) hcx
  exact add_right_cancel (show c+x=0+x by simpa only [zero_add] using he.symm)

def binarySignLabel (r:ℝ) : ZMod 2 := if 0<r then 0 else 1

theorem binarySignLabel_mem (r:ℝ) (hr:r≠0) :
    0<binaryScalarSign (binarySignLabel r)*r := by
  unfold binarySignLabel
  split_ifs with h
  · simpa only [binaryScalarSign_zero,one_mul] using h
  · have hn:r<0 := lt_of_le_of_ne (le_of_not_gt h) hr
    simpa only [binaryScalarSign_one,neg_one_mul,neg_pos] using hn

/-- The actual normalized binary target is a two-point discrete space. -/
def binaryLocalCharacterSignMap (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) : binaryCharacterOpen k I D f j→ZMod 2 :=
  fun z=>binarySignLabel (binaryGeometricCharacterComponent k I D f j z.val.val)

theorem binaryLocalCharacterSignMap_mem (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (z:binaryCharacterOpen k I D f j) :
    z.val∈binaryCharacterSignOpen k I D f j (binaryLocalCharacterSignMap k I D f j z) :=
  binarySignLabel_mem _ z.property

theorem continuous_binaryLocalCharacterSignMap (f : RealSimplex I→D→ℝ) (hf:Continuous f)
    (j : Option D×CharacterIndex 2 k 1) : Continuous (binaryLocalCharacterSignMap k I D f j) := by
  let r : binaryCharacterOpen k I D f j→ℝ :=
    fun z=>binaryGeometricCharacterComponent k I D f j z.val.val
  have hr:Continuous r := (continuous_binaryGeometricCharacterComponent k I D f hf j).comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have he : {z | 0<r z}={z | 0≤r z} := by
    ext z
    constructor
    · intro hz
      change 0<r z at hz
      change 0≤r z
      exact le_of_lt hz
    · intro hz
      change 0≤r z at hz
      change 0<r z
      exact lt_of_le_of_ne hz (Ne.symm z.property)
  have hopen : IsOpen {z | 0<r z} := isOpen_lt continuous_const hr
  have hclosed : IsClosed {z | 0<r z} := by
    rw [he]
    exact isClosed_le continuous_const hr
  have hclopen : IsClopen {z | 0<r z} := ⟨hclosed,hopen⟩
  change Continuous (fun z=>if 0<r z then (0:ZMod 2) else 1)
  apply continuous_if
  · intro z hz
    rw [hclopen.frontier_eq] at hz
    exact hz.elim
  · exact continuous_const.continuousOn
  · exact continuous_const.continuousOn

theorem binaryLocalCharacterSignMap_smul (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex 2 k 1) (g:Multiplicative (Fin k→ZMod 2))
    (z:binaryCharacterOpen k I D f j) :
    binaryLocalCharacterSignMap k I D f j
      ⟨g•z.val,(binaryCharacterOpen_smul_iff k I D f j g z.val).mpr z.property⟩ =
      binaryLocalCharacterSignMap k I D f j z+binarySignCharacter k D j g.toAdd := by
  apply binaryScalarSign_label_unique
    (binaryGeometricCharacterComponent k I D f j (g•z.val).val)
  · exact binaryLocalCharacterSignMap_mem k I D f j _
  · exact binaryCharacterSignOpen_smul k I D f j _ g z.val
      (binaryLocalCharacterSignMap_mem k I D f j z)

end AsymptoticSierksma
