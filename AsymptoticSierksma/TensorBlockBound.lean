module

public import AsymptoticSierksma.TensorWeight
public import AsymptoticSierksma.ScalarFusion
public import AsymptoticSierksma.TensorDecomposition

/-!
# The actual blockwise tensor expansion bound

The scalar wave equation is instantiated with the kernel/image weight of
actual tensor products of cyclic Jordan blocks. There are no tensor-fusion
or representation-ring hypotheses in the advertised conclusions below.
-/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F : Type*) [Field F]

lemma tensorBlockWeight_wave_char (p a r s : ℕ) [CharP F p]
    (hr1 : 1 ≤ r) (hrp : r < p) (hs1 : 1 ≤ s) (hsp : s < p) :
    tensorBlockWeight F a (r+1) s + tensorBlockWeight F a (r-1) s =
      tensorBlockWeight F a r (s+1) + tensorBlockWeight F a r (s-1) := by
  have hr : r-1+1=r := by omega
  have hs : s-1+1=s := by omega
  have hrc : ((r-1+1:ℕ):F) ≠ 0 := by
    rw [hr, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have hsc : ((s-1+1:ℕ):F) ≠ 0 := by
    rw [hs, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hsp
  have h := tensorBlockWeight_wave_succ (F:=F) a (r-1) (s-1) hrc hsc
  simpa only [hr, hs, show r-1+2=r+1 by omega, show s-1+2=s+1 by omega] using h

lemma tensorBlockWeight_projective_recurrence_char (p a r : ℕ) [CharP F p]
    (hr1 : 1 ≤ r) (hrp : r < p) :
    tensorBlockWeight F a (r+1) p + tensorBlockWeight F a (r-1) p =
      2 * tensorBlockWeight F a r p := by
  have hr : r-1+1=r := by omega
  have hrc : ((r-1+1:ℕ):F) ≠ 0 := by
    rw [hr, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have h := tensorBlockWeight_projective_succ (F:=F) a (r-1) p hrc
    (CharP.cast_eq_zero F p)
  simpa only [hr, show r-1+2=r+1 by omega] using h

/-- The actual projective tensor weight vanishes, using only the two-by-block
endpoint recurrence and the tensor unit. -/
theorem tensorBlockWeight_projective (a r : ℕ) [CharP F (2*a+1)]
    (hr : r ≤ 2*a+1) : tensorBlockWeight F a r (2*a+1) = 0 := by
  apply scalarFusion_projective_boundary (tensorBlockWeight F a) (2*a+1)
    (tensorBlockWeight_zero_left (F:=F) a (2*a+1)) ?_ ?_ r hr
  · rw [tensorBlockWeight_one_left (F:=F) a (2*a+1) le_rfl]
    simp
  · intro r hr1 hrp
    exact tensorBlockWeight_projective_recurrence_char F (2*a+1) a r hr1 hrp

/-- Exact half-block tensor weight. This is the integer fusion calculation
for genuine linear operators, not a postulated block-multiplicity rule. -/
theorem tensorBlockWeight_half (a s : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hs : s ≤ 2*a+1) : tensorBlockWeight F a a s = (fusionWeight a s : ℕ) := by
  have ha : 1 ≤ a := by have hp := (Fact.out : (2*a+1).Prime).two_le; omega
  apply scalarFusion_half_eq (tensorBlockWeight F a) a ha
    (tensorBlockWeight_zero_left (F:=F) a)
    (fun s hs => tensorBlockWeight_one_left (F:=F) a s hs)
    (tensorBlockWeight_zero_right (F:=F) a)
    (fun r hr => tensorBlockWeight_projective F a r (Nat.le_of_lt hr))
    (fun r hr => tensorBlockWeight_one_right (F:=F) a r (Nat.le_of_lt hr))
    (fun r s hr1 hrp hs1 hsp => tensorBlockWeight_wave_char F (2*a+1) a r s hr1 hrp hs1 hsp)
    s hs

/-- On bounded cyclic blocks, the integer weight is the actual compression
quotient dimension. -/
theorem tensorBlockWeight_eq_compressionDimension (a r s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hr : r ≤ 2*a+1) (hs : s ≤ 2*a+1) :
    tensorBlockWeight F a r s =
      (compressionDimension a (tensorDifference (shiftBy F r 1) (shiftBy F s 1)) : ℕ) := by
  exact intCompressionDimension_eq_nat a _
    (tensorDifference_pow (2*a+1) _ _ (shift_nilpotent F r _ hr) (shift_nilpotent F s _ hs))

/-- Exact compression dimension of `J_a ⊗ J_s`, for `p=2a+1`. -/
theorem compressionDimension_half_tensor (a s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)] (hs : s ≤ 2*a+1) :
    compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)) =
      fusionWeight a s := by
  have h := tensorBlockWeight_half F a s hs
  rw [tensorBlockWeight_eq_compressionDimension F a a s (by omega) hs] at h
  exact_mod_cast h

/-- The blockwise expansion inequality giving the manuscript's `(p/4)^b`
bound after iteration. All block and tensor hypotheses are proved above. -/
theorem tensor_block_lower_bound (a s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)] (hs : s ≤ 2*a+1) :
    (2*a+1) * min s (2*a+1-s) ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)) := by
  rw [compressionDimension_half_tensor F a s hs]
  exact fusionWeight_expansion a s hs

/-- Uniform tensor expansion for every finite-dimensional cyclic module. -/
theorem tensor_compression_lower_bound
    {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (a : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (T : Module.End F M) (hT : T^(2*a+1)=0) :
    (2*a+1) * compressionDimension a T ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) T) :=
  tensor_lower_bound_of_blockwise a (fun s hs => tensor_block_lower_bound F a s hs) T hT

end AsymptoticSierksma
