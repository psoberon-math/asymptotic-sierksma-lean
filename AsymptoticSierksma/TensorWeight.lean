module

public import AsymptoticSierksma.TensorJordanTwo
public import AsymptoticSierksma.TensorDifference
public import AsymptoticSierksma.BlockDecomposition
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! Integer kernel/image weights and the actual tensor-block wave recurrence. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace AsymptoticSierksma
open Module LinearMap

variable {F M N Q M' N' : Type*} [Field F]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [FiniteDimensional F N]
    [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]
    [AddCommGroup M'] [Module F M'] [FiniteDimensional F M']
    [AddCommGroup N'] [Module F N'] [FiniteDimensional F N']

/-- The integer kernel/image dimension difference, additive without nilpotence hypotheses. -/
def intCompressionDimension (a : ℕ) (T : Module.End F M) : ℤ :=
  (finrank F (LinearMap.ker (T^(a+1))) : ℤ) - finrank F (LinearMap.range (T^a))

omit [FiniteDimensional F M] [FiniteDimensional F N] in
/-- Similarity invariance of the integer weight. -/
theorem intCompressionDimension_similarity (a : ℕ) (e : M ≃ₗ[F] N)
    (T : Module.End F M) (S : Module.End F N)
    (h : e.toLinearMap.comp T = S.comp e.toLinearMap) :
    intCompressionDimension a T = intCompressionDimension a S := by
  unfold intCompressionDimension
  rw [(intertwiningKerEquiv e _ _ (intertwining_pow e T S h (a+1))).finrank_eq,
    (intertwiningRangeEquiv e _ _ (intertwining_pow e T S h a)).finrank_eq]

/-- On a nilpotent cyclic module, the integer weight is the ordinary quotient dimension. -/
theorem intCompressionDimension_eq_nat (a : ℕ) (T : Module.End F M)
    (hT : T^(2*a+1)=0) :
    intCompressionDimension a T = (compressionDimension a T : ℕ) := by
  unfold intCompressionDimension compressionDimension
  exact (Int.ofNat_sub (Submodule.finrank_mono (range_le_ker_of_nilpotent a T hT))).symm

omit [FiniteDimensional F M] [FiniteDimensional F N] in
lemma prodMap_pow_weight (T : Module.End F M) (S : Module.End F N) (n : ℕ) :
    (T.prodMap S)^n = (T^n).prodMap (S^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext x <;> simp [pow_succ, Module.End.mul_apply]

/-- The integer kernel/image weight is additive on actual binary direct sums. -/
theorem intCompressionDimension_prod (a : ℕ) (T : Module.End F M) (S : Module.End F N) :
    intCompressionDimension a (T.prodMap S) =
      intCompressionDimension a T + intCompressionDimension a S := by
  unfold intCompressionDimension
  rw [prodMap_pow_weight, prodMap_pow_weight, LinearMap.ker_prodMap, LinearMap.range_prodMap]
  rw [(Submodule.prodEquiv _ _).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod, Module.finrank_prod]
  push_cast
  ring

/-- Weight of a generator, calculated from its difference from identity. -/
def generatorWeight (a : ℕ) (G : Module.End F M) : ℤ :=
  intCompressionDimension a (G - 1)

theorem generatorWeight_similarity (a : ℕ) (e : M ≃ₗ[F] N)
    (G : Module.End F M) (H : Module.End F N)
    (h : e.toLinearMap.comp G = H.comp e.toLinearMap) :
    generatorWeight a G = generatorWeight a H := by
  apply intCompressionDimension_similarity a e
  ext x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
    map_sub, LinearEquiv.coe_coe] using congrArg (fun z => z - e x) hx

theorem generatorWeight_prod (a : ℕ) (G : Module.End F M) (H : Module.End F N) :
    generatorWeight a (G.prodMap H) = generatorWeight a G + generatorWeight a H := by
  have h : G.prodMap H - 1 = (G - 1).prodMap (H - 1) := by
    ext x <;> rfl
  unfold generatorWeight
  rw [h]
  exact intCompressionDimension_prod a (G - 1) (H - 1)

/-- Tensoring intertwining equivalences preserves generator weight. -/
theorem generatorWeight_tensor_congr (a : ℕ) (e : M ≃ₗ[F] M') (f : N ≃ₗ[F] N')
    (G : Module.End F M) (G' : Module.End F M')
    (H : Module.End F N) (H' : Module.End F N')
    (he : ∀ x, e (G x) = G' (e x)) (hf : ∀ x, f (H x) = H' (f x)) :
    generatorWeight a (TensorProduct.map G H) = generatorWeight a (TensorProduct.map G' H') := by
  apply generatorWeight_similarity a (TensorProduct.congr e f)
  apply TensorProduct.ext'
  intro x y
  simp [he, hf]

/-- Tensoring a binary direct sum distributes the integer weight. -/
theorem generatorWeight_tensor_prod_left (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (G.prodMap H) K) =
      generatorWeight a (TensorProduct.map G K) +
        generatorWeight a (TensorProduct.map H K) := by
  rw [← generatorWeight_prod]
  apply generatorWeight_similarity a (TensorProduct.prodLeft F F M N Q)
  apply TensorProduct.ext'
  rintro ⟨x,y⟩ z
  simp

/-- Commuting the two factors preserves the weight of a tensor generator. -/
theorem generatorWeight_tensor_comm (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) :
    generatorWeight a (TensorProduct.map G H) = generatorWeight a (TensorProduct.map H G) := by
  apply generatorWeight_similarity a (TensorProduct.comm F M N)
  apply TensorProduct.ext'
  intro x y
  simp

/-- Reassociation preserves the weight of a triple tensor generator. -/
theorem generatorWeight_tensor_assoc (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (TensorProduct.map G H) K) =
      generatorWeight a (TensorProduct.map G (TensorProduct.map H K)) := by
  apply generatorWeight_similarity a (TensorProduct.assoc F M N Q)
  exact (TensorProduct.map_map_comp_assoc_eq G H K).symm

/-- Swapping the last two factors of a triple tensor generator preserves its weight. -/
theorem generatorWeight_tensor_swap (a : ℕ)
    (G : Module.End F M) (H : Module.End F N) (K : Module.End F Q) :
    generatorWeight a (TensorProduct.map (TensorProduct.map G H) K) =
      generatorWeight a (TensorProduct.map (TensorProduct.map G K) H) := by
  rw [generatorWeight_tensor_assoc, generatorWeight_tensor_assoc]
  apply generatorWeight_tensor_congr a (LinearEquiv.refl F M) (TensorProduct.comm F N Q)
  · intro x; rfl
  · intro x
    exact (LinearMap.congr_fun (TensorProduct.map_comp_comm_eq K H) x).symm

/-- Actual tensor-block weight, defined by kernel and image dimensions. -/
def tensorBlockWeight (F : Type*) [Field F] (a r s : ℕ) : ℤ :=
  generatorWeight a (TensorProduct.map (1 + shiftBy F r 1) (1 + shiftBy F s 1))

theorem tensorBlockWeight_comm (a r s : ℕ) :
    tensorBlockWeight F a r s = tensorBlockWeight F a s r :=
  generatorWeight_tensor_comm a _ _

/-- The true J₂ decomposition induces this scalar recurrence on tensor weights. -/
theorem tensorBlockWeight_step (a n s : ℕ) (hn : ((n+1:ℕ):F) ≠ 0) :
    tensorBlockWeight F a (n+2) s + tensorBlockWeight F a n s =
      generatorWeight (F:=F) (M:=((Fin 2 → F) ⊗[F] (Fin (n+1) → F)) ⊗[F] (Fin s → F)) a (TensorProduct.map
        (TensorProduct.map (1 + shiftBy F 2 1) (1 + shiftBy F (n+1) 1))
        (1 + shiftBy F s 1)) := by
  obtain ⟨e, he⟩ := tensorJordanTwo_decomposition (F:=F) n hn
  rw [tensorBlockWeight, tensorBlockWeight, ← generatorWeight_tensor_prod_left]
  exact generatorWeight_tensor_congr a e (LinearEquiv.refl F (Fin s → F)) _ _ _ _
    he (fun _ => rfl)

/-- The actual interior wave identity, in successor coordinates. -/
theorem tensorBlockWeight_wave_succ (a n m : ℕ)
    (hn : ((n+1:ℕ):F) ≠ 0) (hm : ((m+1:ℕ):F) ≠ 0) :
    tensorBlockWeight F a (n+2) (m+1) + tensorBlockWeight F a n (m+1) =
      tensorBlockWeight F a (n+1) (m+2) + tensorBlockWeight F a (n+1) m := by
  rw [tensorBlockWeight_comm a (n+1) (m+2), tensorBlockWeight_comm a (n+1) m,
    tensorBlockWeight_step a n (m+1) hn, tensorBlockWeight_step a m (n+1) hm]
  exact generatorWeight_tensor_swap a _ _ _

/-- The projective J₂ decomposition gives the endpoint recurrence. -/
theorem tensorBlockWeight_projective_succ (a n p : ℕ)
    (hn : ((n+1:ℕ):F) ≠ 0) (hp : (p:F)=0) :
    tensorBlockWeight F a (n+2) p + tensorBlockWeight F a n p =
      2 * tensorBlockWeight F a (n+1) p := by
  rw [tensorBlockWeight_step a n p hn, generatorWeight_tensor_swap]
  obtain ⟨e, he⟩ := tensorJordanTwo_projective_decomposition (F:=F) p hp
  have hc := generatorWeight_tensor_congr a e (LinearEquiv.refl F (Fin (n+1) → F))
    _ _ (1 + shiftBy F (n+1) 1) (1 + shiftBy F (n+1) 1) he (fun _ => rfl)
  rw [generatorWeight_tensor_prod_left] at hc
  rw [← hc]
  change tensorBlockWeight F a p (n+1) + tensorBlockWeight F a p (n+1) = _
  rw [tensorBlockWeight_comm a p (n+1)]
  ring

@[simp] theorem tensorBlockWeight_zero_left (a s : ℕ) :
    tensorBlockWeight F a 0 s = 0 := by
  have hdim : finrank F ((Fin 0 → F) ⊗[F] (Fin s → F)) = 0 := by
    rw [Module.finrank_tensorProduct]
    simp
  have hsub (U : Submodule F ((Fin 0 → F) ⊗[F] (Fin s → F))) : finrank F U = 0 := by
    have h := Submodule.finrank_le U
    omega
  unfold tensorBlockWeight generatorWeight intCompressionDimension
  rw [hsub, hsub]
  rfl

@[simp] theorem tensorBlockWeight_zero_right (a r : ℕ) :
    tensorBlockWeight F a r 0 = 0 := by
  rw [tensorBlockWeight_comm, tensorBlockWeight_zero_left]

/-- The one-dimensional Jordan block is the tensor unit. -/
theorem tensorBlockWeight_one_left_raw (a s : ℕ) :
    tensorBlockWeight F a 1 s = intCompressionDimension a (shiftBy F s 1) := by
  have hs : shiftBy F 1 1 = 0 := shiftBy_eq_zero F 1 1 le_rfl
  unfold tensorBlockWeight
  rw [hs, add_zero]
  have hc := generatorWeight_tensor_congr a (LinearEquiv.funUnique (Fin 1) F F)
    (LinearEquiv.refl F (Fin s → F)) (1 : Module.End F (Fin 1 → F))
    (1 : Module.End F F) (1 + shiftBy F s 1) (1 + shiftBy F s 1)
    (fun _ => rfl) (fun _ => rfl)
  rw [hc]
  have hd : generatorWeight a (TensorProduct.map (1 : Module.End F F) (1 + shiftBy F s 1)) =
      generatorWeight a (1 + shiftBy F s 1) := by
    apply generatorWeight_similarity a (TensorProduct.lid F (Fin s → F))
    apply TensorProduct.ext'
    intro x y
    simp
  rw [hd]
  simp [generatorWeight]

theorem tensorBlockWeight_one_left (a s : ℕ) (hs : s ≤ 2*a+1) :
    tensorBlockWeight F a 1 s = (min s (2*a+1-s) : ℕ) := by
  rw [tensorBlockWeight_one_left_raw]
  unfold intCompressionDimension
  rw [finrank_ker_shift, finrank_range_shift]
  omega

theorem tensorBlockWeight_one_right (a r : ℕ) (hr : r ≤ 2*a+1) :
    tensorBlockWeight F a r 1 = (min r (2*a+1-r) : ℕ) := by
  rw [tensorBlockWeight_comm, tensorBlockWeight_one_left a r hr]

/-- The interior wave identity for all indices strictly below the characteristic. -/
theorem tensorBlockWeight_wave (a p : ℕ) [Fact p.Prime] [CharP F p]
    (r s : ℕ) (hr : 1 ≤ r) (hrp : r < p) (hs : 1 ≤ s) (hsp : s < p) :
    tensorBlockWeight F a (r+1) s + tensorBlockWeight F a (r-1) s =
      tensorBlockWeight F a r (s+1) + tensorBlockWeight F a r (s-1) := by
  have hrc : (r:F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p r).not.mpr (Nat.not_dvd_of_pos_of_lt hr hrp)
  have hsc : (s:F) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff F p s).not.mpr (Nat.not_dvd_of_pos_of_lt hs hsp)
  have h := tensorBlockWeight_wave_succ (F:=F) a (r-1) (s-1)
    (by simpa [Nat.sub_add_cancel hr] using hrc)
    (by simpa [Nat.sub_add_cancel hs] using hsc)
  convert h using 1 <;> congr 2 <;> omega

/-- The projective endpoint recurrence is also an actual tensor identity. -/
theorem tensorBlockWeight_projective_recurrence (a p : ℕ) [Fact p.Prime] [CharP F p]
    (r : ℕ) (hr : 1 ≤ r) (hrp : r < p) :
    tensorBlockWeight F a (r+1) p + tensorBlockWeight F a (r-1) p =
      2 * tensorBlockWeight F a r p := by
  have hrc : (r:F) ≠ 0 :=
    (CharP.cast_eq_zero_iff F p r).not.mpr (Nat.not_dvd_of_pos_of_lt hr hrp)
  have h := tensorBlockWeight_projective_succ (F:=F) a (r-1) p
    (by simpa [Nat.sub_add_cancel hr] using hrc) (CharP.cast_eq_zero F p)
  convert h using 1 <;> congr 2 <;> omega

end AsymptoticSierksma
