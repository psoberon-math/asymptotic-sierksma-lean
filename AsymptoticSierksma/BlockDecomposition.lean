module
public import AsymptoticSierksma.JordanBlock
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Dimensions from explicit Jordan decompositions

Similarity invariance and finite direct-sum additivity for the kernel/image
compression. An explicit Jordan decomposition is a visible input: these
lemmas do not assume or claim existence of the required tensor decomposition.
-/

@[expose] public section
noncomputable section
open Module LinearMap Finset
namespace AsymptoticSierksma

section Generic
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]

/-- A similarity carries kernels to kernels. -/
def intertwiningKerEquiv (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    LinearMap.ker T ≃ₗ[F] LinearMap.ker S where
  toFun x := ⟨e x.val, by
    have he := LinearMap.congr_fun h x.val
    change e (T x.val) = S (e x.val) at he
    rw [x.property, map_zero] at he
    exact he.symm⟩
  invFun y := ⟨e.symm y.val, by
    apply e.injective
    have he := LinearMap.congr_fun h (e.symm y.val)
    have hy : S y.val = 0 := y.property
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hy, map_zero] using he⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- A similarity carries images to images. -/
def intertwiningRangeEquiv (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    LinearMap.range T ≃ₗ[F] LinearMap.range S where
  toFun x := ⟨e x.val, by
    obtain ⟨u,hu⟩ := x.property
    refine ⟨e u, ?_⟩
    have he := LinearMap.congr_fun h u
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hu] using he.symm⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨v,hv⟩ := y.property
    refine ⟨e.symm v, ?_⟩
    apply e.injective
    have he := LinearMap.congr_fun h (e.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hv] using he⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma intertwining_pow (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) (n : ℕ) :
    e.toLinearMap.comp (T^n) = (S^n).comp e.toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change e.toLinearMap.comp ((T^n).comp T) = ((S^n).comp S).comp e.toLinearMap
    rw [←comp_assoc, ih, comp_assoc, h, ←comp_assoc]

/-- Dimension of a nested subspace quotient, as a difference of dimensions. -/
lemma finrank_subquotient_of_le [FiniteDimensional F M] (U K : Submodule F M) (hUK : U ≤ K) :
    finrank F (K ⧸ U.comap K.subtype) = finrank F K - finrank F U := by
  rw [Submodule.finrank_quotient, (Submodule.comapSubtypeEquivOfLe hUK).finrank_eq]

/-- The numerical kernel/image dimension. Under the nilpotence condition,
this equals the dimension of the actual compression quotient. -/
def compressionDimension [FiniteDimensional F M] (a : ℕ) (T : Module.End F M) : ℕ :=
  finrank F (LinearMap.ker (T^(a+1))) - finrank F (LinearMap.range (T^a))

lemma compressionDimension_similarity [FiniteDimensional F M] [FiniteDimensional F N]
    (a : ℕ) (e : M ≃ₗ[F] N) (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    compressionDimension a T = compressionDimension a S := by
  unfold compressionDimension
  rw [(intertwiningKerEquiv e _ _ (intertwining_pow e T S h (a+1))).finrank_eq,
    (intertwiningRangeEquiv e _ _ (intertwining_pow e T S h a)).finrank_eq]

lemma range_le_ker_of_nilpotent (a : ℕ) (T : Module.End F M) (hT : T^(2*a+1)=0) :
    LinearMap.range (T^a) ≤ LinearMap.ker (T^(a+1)) := by
  rintro y ⟨x,rfl⟩
  change (T^(a+1)) ((T^a) x) = 0
  rw [←Module.End.mul_apply, ←pow_add]
  have he : a+1+a = 2*a+1 := by omega
  rw [he,hT,LinearMap.zero_apply]

lemma compressionDimension_eq_quotient [FiniteDimensional F M]
    (a : ℕ) (T : Module.End F M) (hT : T^(2*a+1)=0) :
    compressionDimension a T =
      finrank F ((LinearMap.ker (T^(a+1))) ⧸
        (LinearMap.range (T^a)).comap (LinearMap.ker (T^(a+1))).subtype) := by
  rw [finrank_subquotient_of_le _ _ (range_le_ker_of_nilpotent a T hT)]
  rfl

end Generic

section Pi
variable {F ι : Type*} [Field F] [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]

/-- Kernels of a direct sum of operators are the direct sum of their kernels. -/
def piKernelEquiv (T : ∀ i, Module.End F (M i)) :
    LinearMap.ker (LinearMap.piMap T) ≃ₗ[F] (∀ i, LinearMap.ker (T i)) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext (fun i => (x i).property)⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

/-- Images of a direct sum of operators are the direct sum of their images. -/
def piRangeEquiv (T : ∀ i, Module.End F (M i)) :
    LinearMap.range (LinearMap.piMap T) ≃ₗ[F] (∀ i, LinearMap.range (T i)) where
  toFun x i := ⟨x.val i, by
    obtain ⟨u,hu⟩ := x.property
    exact ⟨u i, congrFun hu i⟩⟩
  invFun x := ⟨fun i => (x i).val, by
    choose u hu using fun i => (x i).property
    exact ⟨u, funext hu⟩⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

omit [Fintype ι] in
lemma piMap_pow (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    (LinearMap.piMap T)^n = LinearMap.piMap (fun i => (T i)^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply LinearMap.ext
    intro x
    funext i
    simp [LinearMap.piMap, pow_succ, Module.End.mul_apply]

lemma finrank_ker_piMap_pow [∀ i, FiniteDimensional F (M i)]
    (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    finrank F (LinearMap.ker ((LinearMap.piMap T)^n)) =
      ∑ i, finrank F (LinearMap.ker ((T i)^n)) := by
  rw [piMap_pow, (piKernelEquiv _).finrank_eq, Module.finrank_pi_fintype]

lemma finrank_range_piMap_pow [∀ i, FiniteDimensional F (M i)]
    (T : ∀ i, Module.End F (M i)) (n : ℕ) :
    finrank F (LinearMap.range ((LinearMap.piMap T)^n)) =
      ∑ i, finrank F (LinearMap.range ((T i)^n)) := by
  rw [piMap_pow, (piRangeEquiv _).finrank_eq, Module.finrank_pi_fintype]

lemma compressionDimension_piMap [∀ i, FiniteDimensional F (M i)]
    (a : ℕ) (T : ∀ i, Module.End F (M i))
    (hUK : ∀ i, LinearMap.range ((T i)^a) ≤ LinearMap.ker ((T i)^(a+1))) :
    compressionDimension a (LinearMap.piMap T) = ∑ i, compressionDimension a (T i) := by
  unfold compressionDimension
  rw [finrank_ker_piMap_pow, finrank_range_piMap_pow]
  exact (Finset.sum_tsub_distrib Finset.univ (fun i _ => Submodule.finrank_mono (hUK i))).symm

end Pi

section Blocks
variable (F : Type*) [Field F] {ι : Type*} [Fintype ι]

/-- The actual compression dimension of a finite direct sum of nilpotent blocks. -/
theorem compressionDimension_blocks (a : ℕ) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1) :
    compressionDimension a (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)) =
      ∑ i, min (sizes i) (2*a+1-sizes i) := by
  rw [compressionDimension_piMap]
  · apply Finset.sum_congr rfl
    intro i hi
    unfold compressionDimension
    rw [finrank_ker_shift, finrank_range_shift]
    have h := hs i
    omega
  · intro i
    rw [shiftBy_pow, shiftBy_pow, range_shiftBy, ker_shiftBy]
    intro f hf j hj
    apply hf j
    have h := hs i
    omega

/-- Any explicit Jordan decomposition gives the stated weighted block count.
Existence of a decomposition is a visible hypothesis of this bridge lemma. -/
theorem compressionDimension_of_jordan
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : ℕ) (T : Module.End F V) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1)
    (e : V ≃ₗ[F] (∀ i, Fin (sizes i) → F))
    (he : e.toLinearMap.comp T =
      (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap) :
    compressionDimension a T = ∑ i, min (sizes i) (2*a+1-sizes i) := by
  rw [compressionDimension_similarity a e T _ he, compressionDimension_blocks F a sizes hs]

/-- The actual kernel/image quotient has the weighted dimension of any explicit
finite Jordan decomposition. -/
theorem finrank_subquotient_of_jordan
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : ℕ) (T : Module.End F V) (sizes : ι → ℕ)
    (hs : ∀ i, sizes i ≤ 2*a+1)
    (e : V ≃ₗ[F] (∀ i, Fin (sizes i) → F))
    (he : e.toLinearMap.comp T =
      (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap) :
    finrank F ((LinearMap.ker (T^(a+1))) ⧸
      (LinearMap.range (T^a)).comap (LinearMap.ker (T^(a+1))).subtype) =
      ∑ i, min (sizes i) (2*a+1-sizes i) := by
  have hT : T^(2*a+1) = 0 := by
    apply LinearMap.ext
    intro x
    apply e.injective
    have h := LinearMap.congr_fun (intertwining_pow e T _ he (2*a+1)) x
    rw [piMap_pow] at h
    have hz : (LinearMap.piMap (fun i => (shiftBy F (sizes i) 1)^(2*a+1))) = 0 := by
      apply LinearMap.ext
      intro f
      funext i
      change ((shiftBy F (sizes i) 1)^(2*a+1)) (f i) = 0
      rw [shift_nilpotent F _ _ (hs i), LinearMap.zero_apply]
    rw [hz] at h
    simpa using h
  rw [←compressionDimension_eq_quotient a T hT,
    compressionDimension_of_jordan F a T sizes hs e he]

end Blocks
end AsymptoticSierksma
