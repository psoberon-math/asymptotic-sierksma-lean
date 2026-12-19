module
public import AsymptoticSierksma.CharacterProjection
public import AsymptoticSierksma.CharacterFourier
public import AsymptoticSierksma.ZeroFreeEquivariance
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual linear character associated with a vector over the prime field. -/
def vectorLinearCharacter (p k : ℕ) (c : Fin k→ZMod p) : (Fin k→ZMod p)→+ZMod p where
  toFun x := ∑i,c i*x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

/-- The chosen geometric projection is the negative Fourier coordinate,
matching the specified rotation sign. -/
theorem characterProjection_eq_fourier (p k : ℕ) [NeZero p]
    (c : Fin k→ZMod p) (g : (Fin k→ZMod p)→ℝ) :
    characterProjection p (vectorLinearCharacter p k c) g=characterFourier p k (-c) g := by
  simp only [characterProjection,characterFourier,vectorLinearCharacter,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,vectorCharacter,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- Every block of the actual reduced coordinate test map has sum zero. -/
theorem geometricTestMap_sum_zero (I G D : Type*) [Fintype I] [Nonempty I]
    [Fintype G] [Nonempty G] (f : RealSimplex I→D→ℝ) (z : DeletedJoin I G) (j : Option D) :
    ∑x : G,geometricTestMap I G D f z x j=0 := by
  have hn : (Fintype.card G : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [geometricTestMap,centerValues,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn,sub_self]

/-- A nonzero actual test map has a nonzero coordinate block. -/
theorem exists_nonzero_testMap_block (I G D : Type*) [Fintype I] [Nonempty I]
    [Fintype G] [Nonempty G] (f : RealSimplex I→D→ℝ) (z : DeletedJoin I G)
    (hz : geometricTestMap I G D f z≠0) :
    ∃j : Option D,(fun x=>geometricTestMap I G D f z x j)≠0 := by
  by_contra h
  push Not at h
  apply hz
  funext x j
  exact congrFun (h j) x

section Odd
variable (a k : ℕ) [Fact (2*a+1).Prime] (I D : Type*)
    [Fintype I] [Nonempty I]

/-- Exactly one plane from each opposite-character pair detects some block
of every nonzero reduced real test-map vector. -/
theorem exists_odd_geometricCharacterComponent_ne_zero
    (f : RealSimplex I→D→ℝ) (z : DeletedJoin I (Fin k→ZMod (2*a+1)))
    (hz : geometricTestMap I (Fin k→ZMod (2*a+1)) D f z≠0) :
    ∃j : Option D,∃u : CharacterIndex (2*a+1) k a,
      geometricCharacterComponent (2*a+1) I (Fin k→ZMod (2*a+1)) D f
        (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a u)) j z≠0 := by
  obtain ⟨j,hj⟩ := exists_nonzero_testMap_block I (Fin k→ZMod (2*a+1)) D f z hz
  obtain ⟨u,hu⟩ := exists_half_characterFourier_ne_zero a k
    (fun x=>geometricTestMap I (Fin k→ZMod (2*a+1)) D f z x j)
    (geometricTestMap_sum_zero I (Fin k→ZMod (2*a+1)) D f z j) hj
  refine ⟨j,u,?_⟩
  unfold geometricCharacterComponent
  rw [characterProjection_eq_fourier,characterFourier_neg]
  exact star_ne_zero.mpr hu

/-- The local nonzero-character opens on the actual closed zero-free
realization, indexed by the same selected character factors as the cochain product. -/
def oddCharacterOpen (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) :
    Set {z : DeletedJoin I (Fin k→ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ZMod (2*a+1)) f z} :=
  Subtype.val ⁻¹' characterComponentOpen (2*a+1) I (Fin k→ZMod (2*a+1)) D f
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)) j.1

theorem isOpen_oddCharacterOpen (f : RealSimplex I→D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex (2*a+1) k a) : IsOpen (oddCharacterOpen a k I D f j) :=
  (isOpen_characterComponentOpen (2*a+1) I (Fin k→ZMod (2*a+1)) D f hf _ _).preimage continuous_subtype_val

/-- These concrete invariant opens cover the whole zero-free realization.
Fourier injectivity is proved, not assumed as a decomposition hypothesis. -/
theorem oddCharacterOpens_cover (f : RealSimplex I→D→ℝ) :
    (⋃j,oddCharacterOpen a k I D f j)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨j,u,hu⟩ := exists_odd_geometricCharacterComponent_ne_zero a k I D f z.val
    (testMap_ne_zero_on_zeroFreeRealization I (Fin k→ZMod (2*a+1)) f z.property)
  exact Set.mem_iUnion.mpr ⟨(j,u),hu⟩

theorem oddCharacterOpen_translate_iff (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) (t : Fin k→ZMod (2*a+1))
    (z : {z : DeletedJoin I (Fin k→ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ZMod (2*a+1)) f z}) :
    permuteZeroFreePoint I (Fin k→ZMod (2*a+1)) D f (Equiv.addRight t) z∈
      oddCharacterOpen a k I D f j ↔ z∈oddCharacterOpen a k I D f j :=
  characterComponentOpen_translate_iff (2*a+1) I (Fin k→ZMod (2*a+1)) D f _ _ t z.val

/-- Every selected local open carries the genuine normalized map to the
character circle; this is the geometric input for the local degree-two comparison. -/
def oddLocalCharacterCircleMap (f : RealSimplex I→D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) : oddCharacterOpen a k I D f j→Circle :=
  fun z=>localCharacterCircleMap (2*a+1) I (Fin k→ZMod (2*a+1)) D f
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)) j.1 ⟨z.val.val,z.property⟩

theorem continuous_oddLocalCharacterCircleMap (f : RealSimplex I→D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex (2*a+1) k a) :
    Continuous (oddLocalCharacterCircleMap a k I D f j) :=
  (continuous_localCharacterCircleMap (2*a+1) I (Fin k→ZMod (2*a+1)) D f hf _ _).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun z=>z.property))

/-- One uniform mesh threshold makes every small closed simplex lie wholly
in a selected local-character open, as required by the relative cup argument. -/
theorem exists_oddCharacter_mesh [Fintype D]
    (f : RealSimplex I→D→ℝ) (hf : Continuous f) :
    ∃ε : ℝ,0<ε ∧ ∀S : Set {z : DeletedJoin I (Fin k→ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ZMod (2*a+1)) f z},
      S.Nonempty → Metric.diam S≤ε →
        ∃j : Option D×CharacterIndex (2*a+1) k a,S⊆oddCharacterOpen a k I D f j :=
  CompactSpace.lebesgue_number_lemma (oddCharacterOpen a k I D f)
    (isOpen_oddCharacterOpen a k I D f hf) (oddCharacterOpens_cover a k I D f)

end Odd
end AsymptoticSierksma
