module
public import AsymptoticSierksma.JordanBlock
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
/-!
# Explicit two-by-block cyclic tensor decomposition

The action of `(1+N₂) ⊗ (1+N_s)` is identified with two rows, then conjugated
by an invertible row scaling to the additive two-chain shift. Explicit long
and short chains give the non-projective decomposition; a triangular shear
gives the projective case. No Jordan classification or tensor-product rule
is assumed. This implements shortcut 3 of the companion note read at commit
6ba4d702 of PR 133 and supplies a building block for the full tensor rank bound.
-/

@[expose] public section
namespace AsymptoticSierksma
open Module
variable {F : Type*} [Field F]

/-- Extend a coordinate vector by zero. -/
def padVec {n : ℕ} (v : Fin n → F) (i : ℕ) : F :=
  if h : i < n then v ⟨i,h⟩ else 0
@[simp] lemma padVec_lt {n i : ℕ} (v : Fin n → F) (h : i < n) :
    padVec v i = v ⟨i,h⟩ := by simp [padVec,h]
@[simp] lemma padVec_ge {n i : ℕ} (v : Fin n → F) (h : n ≤ i) :
    padVec v i = 0 := by simp [padVec,show ¬i<n by omega]
@[simp] lemma padVec_zero (n i : ℕ) : padVec (0 : Fin n → F) i = 0 := by
  simp [padVec]
lemma padVec_add {n : ℕ} (v w : Fin n → F) (i : ℕ) :
    padVec (v+w) i = padVec v i + padVec w i := by
  simp only [padVec]; split_ifs <;> simp
lemma padVec_smul {n : ℕ} (c : F) (v : Fin n → F) (i : ℕ) :
    padVec (c • v) i = c * padVec v i := by
  simp only [padVec]; split_ifs <;> simp
lemma padVec_shift {n : ℕ} (v : Fin n → F) (i : ℕ) :
    padVec ((shiftBy F n 1) v) i = padVec v (i+1) := by
  unfold padVec
  by_cases hi : i < n
  · simp only [hi, dite_true, shiftBy, LinearMap.coe_mk, AddHom.coe_mk]
  · have hi1 : ¬i+1<n := by omega
    simp [hi,hi1]

/-- Candidate long/short chains for the additive two-row Jordan operator.
The source blocks have sizes `n+2` and `n`, and both target rows have size `n+1`. -/
def jordanTwoChains (n : ℕ) :
    ((Fin (n+2) → F) × (Fin n → F)) →ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) where
  toFun uv :=
    (fun i => (((n+1 : ℕ) : F) - i.val) * padVec uv.1 i.val -
       (i.val : F) * padVec uv.2 (i.val-1),
     fun i => padVec uv.1 (i.val+1) + padVec uv.2 i.val)
  map_add' uv wz := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, padVec_add, Pi.add_apply] <;> ring
  map_smul' c uv := by
    ext i <;> dsimp <;> simp only [padVec_smul] <;> ring

lemma jordanTwoChains_injective (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    Function.Injective (jordanTwoChains (F:=F) n) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  have hf (i : Fin (n+1)) :
      (((n+1 : ℕ) : F) - i.val) * padVec u i.val -
        (i.val : F) * padVec v (i.val-1) = 0 :=
    congrFun (congrArg Prod.fst h) i
  have hg (i : Fin (n+1)) : padVec u (i.val+1) + padVec v i.val = 0 :=
    congrFun (congrArg Prod.snd h) i
  have hv : v = 0 := by
    funext i
    have h1 := hf i.succ
    have h2 := hg i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel,
      padVec_lt _ i.isLt, padVec_lt _ (show i.val+1<n+2 by omega)] at h1 h2
    change v i = 0
    apply (mul_eq_zero.mp (show ((n+1:ℕ):F) * v i = 0 by linear_combination -h1 + (((n+1:ℕ):F) - (i.val+1:ℕ)) * h2)).resolve_left hn
  have hu : u = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := hf ⟨0,by omega⟩
      simp only [Nat.cast_zero, sub_zero, zero_mul, sub_zero,
        padVec_lt _ (show 0<n+2 by omega)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hn
    · change u j.succ = 0
      have hj := hg j
      rw [hv, padVec_zero, add_zero] at hj
      rw [padVec_lt _ (show j.val+1<n+2 by omega)] at hj
      have hidx : (⟨j.val+1, (by omega : j.val+1<n+2)⟩ : Fin (n+2)) = j.succ := Fin.ext (by simp)
      simpa only [hidx] using hj
  simp [hu,hv]

lemma pad_jordanTwoChains_fst (n j : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    padVec ((jordanTwoChains n uv).1) j =
      (((n+1:ℕ):F) - j) * padVec uv.1 j - (j:F) * padVec uv.2 (j-1) := by
  by_cases hj : j < n+1
  · rw [padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega)]
    by_cases he : j = n+1
    · subst j
      simp
    · rw [padVec_ge _ (show n+2 ≤ j by omega),
          padVec_ge _ (show n ≤ j-1 by omega)]
      simp

lemma pad_jordanTwoChains_snd (n j : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    padVec ((jordanTwoChains n uv).2) j = padVec uv.1 (j+1) + padVec uv.2 j := by
  by_cases hj : j < n+1
  · rw [padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega), padVec_ge _ (show n+2 ≤ j+1 by omega),
        padVec_ge _ (show n ≤ j by omega)]
    simp

/-- Additive two-row Jordan operator, in actual tensor coordinates. -/
def additiveJordanTwo (n : ℕ) : Module.End F ((Fin n → F) × (Fin n → F)) :=
  (((shiftBy F n 1).comp (LinearMap.fst F _ _)) + LinearMap.snd F _ _).prod
    ((shiftBy F n 1).comp (LinearMap.snd F _ _))

/-- Direct sum of the long and short nilpotent Jordan blocks. -/
def splitJordanTwo (n : ℕ) : Module.End F ((Fin (n+2) → F) × (Fin n → F)) :=
  (shiftBy F (n+2) 1).prodMap (shiftBy F n 1)

lemma jordanTwoChains_intertwines (n : ℕ)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    jordanTwoChains n (splitJordanTwo n uv) =
      additiveJordanTwo (n+1) (jordanTwoChains n uv) := by
  apply Prod.ext
  · funext i
    change (((n+1:ℕ):F)-i.val) * padVec ((shiftBy F (n+2) 1) uv.1) i.val -
        (i.val:F)*padVec ((shiftBy F n 1) uv.2) (i.val-1) =
      padVec ((jordanTwoChains n uv).1) (i.val+1) +
        (padVec uv.1 (i.val+1) + padVec uv.2 i.val)
    rw [pad_jordanTwoChains_fst, padVec_shift, padVec_shift]
    by_cases hi : i.val = 0
    · simp only [hi, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
      push_cast
      ring
  · funext i
    change padVec ((shiftBy F (n+2) 1) uv.1) (i.val+1) +
        padVec ((shiftBy F n 1) uv.2) i.val =
      padVec ((jordanTwoChains n uv).2) (i.val+1)
    rw [padVec_shift, padVec_shift, pad_jordanTwoChains_snd]

/-- Explicit Clebsch-Gordan isomorphism for a size-two block and a size-`n+1`
block, provided `n+1` is nonzero in the coefficient field. -/
noncomputable def jordanTwoEquiv (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) :=
  (jordanTwoChains n).linearEquivOfInjective (jordanTwoChains_injective n hn) (by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega)

@[simp] lemma jordanTwoEquiv_apply (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0)
    (uv : (Fin (n+2) → F) × (Fin n → F)) :
    jordanTwoEquiv n hn uv = jordanTwoChains n uv := rfl

/-- A unipotent shift, constructed from the proved nilpotence of the shift. -/
noncomputable def unipotentShiftEquiv (s : ℕ) : (Fin s → F) ≃ₗ[F] (Fin s → F) :=
  LinearEquiv.ofBijective (1 + shiftBy F s 1)
    ((Module.End.isUnit_iff _).mp
      (IsNilpotent.isUnit_one_add ⟨s, shift_nilpotent F s s le_rfl⟩))

@[simp] lemma unipotentShiftEquiv_apply (s : ℕ) (v : Fin s → F) :
    unipotentShiftEquiv s v = v + shiftBy F s 1 v := rfl

/-- Change of tensor coordinates replacing the second row by `(1+N)` times it. -/
noncomputable def jordanTwoScale (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (LinearEquiv.refl F (Fin s → F)).prodCongr (unipotentShiftEquiv s)

/-- Difference from the identity of the cyclic tensor generator
`(1+N₂) ⊗ (1+N_s)`, written in the two coordinate rows. -/
def cyclicJordanTwo (s : ℕ) : Module.End F ((Fin s → F) × (Fin s → F)) :=
  (((shiftBy F s 1).comp (LinearMap.fst F _ _)) +
    (1 + shiftBy F s 1).comp (LinearMap.snd F _ _)).prod
    ((shiftBy F s 1).comp (LinearMap.snd F _ _))

lemma jordanTwoScale_intertwines (s : ℕ) (v : (Fin s → F) × (Fin s → F)) :
    jordanTwoScale s (cyclicJordanTwo s v) =
      additiveJordanTwo s (jordanTwoScale s v) := by
  apply Prod.ext
  · rfl
  · change (shiftBy F s 1) v.2 + (shiftBy F s 1) ((shiftBy F s 1) v.2) =
      (shiftBy F s 1) (v.2 + (shiftBy F s 1) v.2)
    rw [map_add]

/-- Explicit decomposition of the cyclic tensor difference into Jordan blocks
of sizes `n+2` and `n`; valid whenever the intervening size `n+1` is nonzero. -/
noncomputable def cyclicJordanTwoEquiv (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
      ((Fin (n+1) → F) × (Fin (n+1) → F)) :=
  (jordanTwoEquiv n hn).trans (jordanTwoScale (n+1)).symm

/-- Actual two-by-block decomposition, including the intertwining relation.
This is the non-projective `J₂ ⊗ J_s = J_(s+1) ⊕ J_(s−1)` recurrence. -/
theorem cyclicJordanTwoEquiv_intertwines (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0)
    (v : (Fin (n+2) → F) × (Fin n → F)) :
    cyclicJordanTwoEquiv n hn (splitJordanTwo n v) =
      cyclicJordanTwo (n+1) (cyclicJordanTwoEquiv n hn v) := by
  apply (jordanTwoScale (n+1)).injective
  rw [jordanTwoScale_intertwines]
  simp only [cyclicJordanTwoEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, jordanTwoEquiv_apply]
  exact jordanTwoChains_intertwines n v

/-- Triangular change of coordinates for the projective two-by-block case. -/
def jordanTwoProjectiveChains (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) where
  toFun uv := (fun i => uv.1 i - (i.val:F) * padVec uv.2 (i.val-1), uv.2)
  invFun fg := (fun i => fg.1 i + (i.val:F) * padVec fg.2 (i.val-1), fg.2)
  left_inv uv := by ext i <;> dsimp <;> ring
  right_inv uv := by ext i <;> dsimp <;> ring
  map_add' uv fg := by ext i <;> dsimp <;> rw [padVec_add] <;> ring
  map_smul' c uv := by ext i <;> dsimp <;> rw [padVec_smul] <;> ring

lemma pad_jordanTwoProjectiveChains_fst (s j : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    padVec ((jordanTwoProjectiveChains s uv).1) j =
      padVec uv.1 j - (j:F) * padVec uv.2 (j-1) := by
  by_cases hj : j < s
  · rw [padVec_lt _ hj, padVec_lt _ hj]; rfl
  · rw [padVec_ge _ (by omega),padVec_ge _ (by omega)]
    by_cases he : j=s
    · subst j; rw [hs]; simp
    · rw [padVec_ge _ (show s ≤ j-1 by omega)]; simp

/-- When the block size vanishes in the field, the two-row additive operator
splits as two equal blocks. -/
lemma jordanTwoProjectiveChains_intertwines (s : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    jordanTwoProjectiveChains s
      (((shiftBy F s 1).prodMap (shiftBy F s 1)) uv) =
      additiveJordanTwo s (jordanTwoProjectiveChains s uv) := by
  apply Prod.ext
  · funext i
    change padVec uv.1 (i.val+1) - (i.val:F) *
        padVec ((shiftBy F s 1) uv.2) (i.val-1) =
      padVec ((jordanTwoProjectiveChains s uv).1) (i.val+1) + uv.2 i
    rw [pad_jordanTwoProjectiveChains_fst _ _ hs, padVec_shift]
    have hv : padVec uv.2 i.val = uv.2 i := padVec_lt _ i.isLt
    by_cases hi : i.val=0
    · simp only [hi,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one] at *
      rw [hv]
      ring
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
      simp only [Nat.add_sub_cancel, hv]
      push_cast
      ring
  · rfl

/-- Explicit projective tensor decomposition into two size-`s` blocks. -/
noncomputable def cyclicJordanTwoProjectiveEquiv (s : ℕ) :
    ((Fin s → F) × (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (jordanTwoProjectiveChains s).trans (jordanTwoScale s).symm

/-- Actual projective `J₂ ⊗ J_p = J_p ⊕ J_p` recurrence in characteristic p. -/
theorem cyclicJordanTwoProjectiveEquiv_intertwines (s : ℕ) (hs : (s:F)=0)
    (uv : (Fin s → F) × (Fin s → F)) :
    cyclicJordanTwoProjectiveEquiv s
      (((shiftBy F s 1).prodMap (shiftBy F s 1)) uv) =
      cyclicJordanTwo s (cyclicJordanTwoProjectiveEquiv s uv) := by
  apply (jordanTwoScale s).injective
  rw [jordanTwoScale_intertwines]
  simp only [cyclicJordanTwoProjectiveEquiv,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact jordanTwoProjectiveChains_intertwines s hs uv

open scoped TensorProduct

/-- Canonical coordinates identify a genuine two-by-`s` tensor product with two rows. -/
noncomputable def twoTensorCoordinates (s : ℕ) :
    ((Fin 2 → F) ⊗[F] (Fin s → F)) ≃ₗ[F] ((Fin s → F) × (Fin s → F)) :=
  (TensorProduct.comm F _ _).trans
    ((TensorProduct.piScalarRight F F (Fin s → F) (Fin 2)).trans
      (LinearEquiv.finTwoArrow F (Fin s → F)))

@[simp] theorem twoTensorCoordinates_tmul (s : ℕ) (u : Fin 2 → F) (v : Fin s → F) :
    twoTensorCoordinates s (u ⊗ₜ[F] v) = (u 0 • v, u 1 • v) := by
  simp [twoTensorCoordinates, LinearEquiv.finTwoArrow]

/-- The genuine tensor generator is the coordinate operator used in the decomposition. -/
theorem twoTensorCoordinates_generator (s : ℕ)
    (v : (Fin 2 → F) ⊗[F] (Fin s → F)) :
    twoTensorCoordinates s
      (TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F s 1) v) =
      twoTensorCoordinates s v + cyclicJordanTwo s (twoTensorCoordinates s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, twoTensorCoordinates_tmul, twoTensorCoordinates_tmul]
    apply Prod.ext
    · change ((u 0 + (shiftBy F 2 1 u) 0) • (v + shiftBy F s 1 v)) =
        u 0 • v + ((shiftBy F s 1) (u 0 • v) +
          (u 1 • v + (shiftBy F s 1) (u 1 • v)))
      have h0 : (shiftBy F 2 1 u) 0 = u 1 := by simp [shiftBy]
      rw [h0, map_smul, map_smul]
      module
    · change ((u 1 + (shiftBy F 2 1 u) 1) • (v + shiftBy F s 1 v)) =
        u 1 • v + (shiftBy F s 1) (u 1 • v)
      have h1 : (shiftBy F 2 1 u) 1 = 0 := by simp [shiftBy]
      rw [h1, add_zero, map_smul, smul_add]
  | add v w hv hw =>
    simp only [map_add, hv, hw]
    abel

/-- Genuine tensor-product Clebsch-Gordan decomposition, with its generator action.
For characteristic p and `n+1<p`, this is `J₂⊗J_(n+1) ≃ J_(n+2)⊕J_n`. -/
theorem tensorJordanTwo_decomposition (n : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    ∃ e : ((Fin (n+2) → F) × (Fin n → F)) ≃ₗ[F]
        ((Fin 2 → F) ⊗[F] (Fin (n+1) → F)),
      ∀ v, e (((1 + shiftBy F (n+2) 1).prodMap (1 + shiftBy F n 1)) v) =
        TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F (n+1) 1) (e v) := by
  let e := (cyclicJordanTwoEquiv n hn).trans (twoTensorCoordinates (n+1)).symm
  refine ⟨e, ?_⟩
  intro v
  apply (twoTensorCoordinates (n+1)).injective
  rw [twoTensorCoordinates_generator]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hv : ((1 + shiftBy F (n+2) 1).prodMap (1 + shiftBy F n 1)) v =
      v + splitJordanTwo n v := by rfl
  rw [hv, map_add, cyclicJordanTwoEquiv_intertwines]

/-- Genuine projective tensor-product decomposition in the vanishing-size case.
In characteristic p and size p, this is `J₂⊗J_p ≃ J_p⊕J_p`. -/
theorem tensorJordanTwo_projective_decomposition (s : ℕ) (hs : (s:F)=0) :
    ∃ e : ((Fin s → F) × (Fin s → F)) ≃ₗ[F]
        ((Fin 2 → F) ⊗[F] (Fin s → F)),
      ∀ v, e (((1 + shiftBy F s 1).prodMap (1 + shiftBy F s 1)) v) =
        TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F s 1) (e v) := by
  let e := (cyclicJordanTwoProjectiveEquiv (F:=F) s).trans (twoTensorCoordinates s).symm
  refine ⟨e, ?_⟩
  intro v
  apply (twoTensorCoordinates s).injective
  rw [twoTensorCoordinates_generator]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hv : ((1 + shiftBy F s 1).prodMap (1 + shiftBy F s 1)) v =
      v + ((shiftBy F s 1).prodMap (shiftBy F s 1)) v := by rfl
  rw [hv, map_add, cyclicJordanTwoProjectiveEquiv_intertwines s hs]

end AsymptoticSierksma
