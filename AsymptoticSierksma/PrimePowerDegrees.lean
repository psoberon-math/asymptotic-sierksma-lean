module
public import AsymptoticSierksma.PrimeCount
public import Mathlib.Data.Nat.Choose.Multinomial
@[expose] public section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual coordinate dimensions in the prime-power representation. -/
def manuscriptDegrees (p k d : ℕ) (i : Fin k) : ℕ := (d+1)*(p-1)*p^i.val

/-- The half-degrees of the winding cup powers at an odd prime. -/
def manuscriptHalfDegrees (p k d : ℕ) (i : Fin k) : ℕ := (d+1)*((p-1)/2)*p^i.val

/-- Integral geometric series, including `p=1` and an empty coordinate set. -/
theorem sum_pred_mul_pow (p k : ℕ) (hp : 1≤p) :
    (∑ i : Fin k,(p-1)*p^i.val)=p^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    have hpk : 1≤p^k := one_le_pow₀ hp
    have hp' : p-1+1=p := Nat.sub_add_cancel hp
    have hpk' : p^k-1+1=p^k := Nat.sub_add_cancel hpk
    have hprod : 1≤p^k*p := by simpa using Nat.mul_le_mul hpk hp
    have hprod' := Nat.sub_add_cancel hprod
    nlinarith

/-- The factor dimensions sum to the original deleted-join dimension. -/
theorem sum_manuscriptDegrees (p k d : ℕ) (hp : 1≤p) :
    (∑ i,manuscriptDegrees p k d i)=(p^k-1)*(d+1) := by
  simp only [manuscriptDegrees,mul_assoc,←Finset.mul_sum,sum_pred_mul_pow p k hp]
  exact Nat.mul_comm _ _

theorem manuscriptDegrees_pos (p k d : ℕ) (hp : 2≤p) (i : Fin k) :
    0<manuscriptDegrees p k d i := by
  unfold manuscriptDegrees
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (pow_pos (by omega) _)

/-- The odd coordinate dimensions are twice exactly the displayed cup degrees. -/
theorem twice_manuscriptHalfDegrees (p k d : ℕ) [Fact p.Prime] (hp : 2<p) :
    (fun i=>2*manuscriptHalfDegrees p k d i)=manuscriptDegrees p k d := by
  funext i
  have he := prime_top_dimension_even p 0 hp
  simp only [Nat.zero_add,Nat.mul_one] at he
  simp only [manuscriptHalfDegrees,manuscriptDegrees]
  calc
    2*((d+1)*((p-1)/2)*p^i.val) = (d+1)*(2*((p-1)/2))*p^i.val := by ring
    _ = _ := by rw [he]

/-- The odd cup factors have exactly the required total top dimension. -/
theorem sum_twice_manuscriptHalfDegrees (p k d : ℕ) [Fact p.Prime] (hp : 2<p) :
    (∑ i,2*manuscriptHalfDegrees p k d i)=(p^k-1)*(d+1) := by
  rw [twice_manuscriptHalfDegrees p k d hp]
  exact sum_manuscriptDegrees p k d (by omega)

theorem manuscriptHalfDegrees_pos (p k d : ℕ) (hp : 2<p) (i : Fin k) :
    0<manuscriptHalfDegrees p k d i := by
  unfold manuscriptHalfDegrees
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (by omega)) (pow_pos (by omega) _)

/-- The binary sign degrees are exactly `(d+1)2^i`, with no parity restriction. -/
theorem manuscriptDegrees_two (k d : ℕ) :
    manuscriptDegrees 2 k d = fun i=>(d+1)*2^i.val := by
  funext i
  simp [manuscriptDegrees]

end AsymptoticSierksma
