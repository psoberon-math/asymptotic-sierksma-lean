module
public import AsymptoticSierksma.PrimePowerSierksma
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem multinomial_range_le_four_pow (f : ℕ → ℕ)
    (h : ∀ k, ∑ i∈Finset.range k,f i ≤ f k) (n : ℕ) :
    Nat.multinomial (Finset.range n) f ≤ 4^(∑ i∈Finset.range n,f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Nat.multinomial_insert (by simp),Finset.sum_insert (by simp)]
    calc
      _ ≤ 2^(f n+∑i∈Finset.range n,f i)*4^(∑i∈Finset.range n,f i) :=
        Nat.mul_le_mul (Nat.choose_le_two_pow _ _) ih
      _ ≤ 2^(2*f n)*4^(∑i∈Finset.range n,f i) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by omega) (by have := h n; omega)
      _ = _ := by rw [pow_add,show (4:ℕ)=2^2 from rfl,pow_mul]

theorem geometric_degree_prefix_le (p D k : ℕ) (hp : 2≤p) :
    ∑ i∈Finset.range k,D*(p-1)*p^i ≤ D*p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    calc
      _ ≤ D*p^k+D*(p-1)*p^k := Nat.add_le_add_right ih _
      _ = D*(p^k*p) := by
        have hsub : p-1+1=p := by omega
        calc
          _ = D*p^k*((p-1)+1) := by ring
          _ = _ := by rw [hsub,mul_assoc]

theorem geometric_multinomial_le_four_pow_sum (p k d : ℕ) (hp : 2≤p) :
    Nat.multinomial Finset.univ (fun i : Fin k => (d+1)*(p-1)*p^i.val) ≤
      4^(∑i:Fin k,(d+1)*(p-1)*p^i.val) := by
  have h := multinomial_range_le_four_pow (fun i=>(d+1)*(p-1)*p^i) (by
    intro j
    calc
      _ ≤ (d+1)*p^j := geometric_degree_prefix_le p (d+1) j hp
      _ ≤ (d+1)*(p-1)*p^j := by
        apply Nat.mul_le_mul_right
        exact Nat.le_mul_of_pos_right (d+1) (by omega)) k
  simpa only [Nat.multinomial,←Fin.sum_univ_eq_sum_range,←Fin.prod_univ_eq_prod_range] using h

/-- The exact manuscript staircase multiplicity is at most four to its
actual total dimension. This numerical bound needs no geometric premise. -/
theorem manuscript_staircase_le_four_pow (p k d : ℕ) (hp : 2≤p) :
    Nat.multinomial Finset.univ (manuscriptDegrees p k d) ≤
      4^((p^k-1)*(d+1)) := by
  have h := geometric_multinomial_le_four_pow_sum p k d hp
  change Nat.multinomial Finset.univ (manuscriptDegrees p k d) ≤
    4^(∑i,manuscriptDegrees p k d i) at h
  rw [sum_manuscriptDegrees p k d (by omega)] at h
  exact h

/-- The continuous prime-power count with the staircase factor absorbed
into the universal constant sixteen, for the actual original-label count. -/
theorem continuous_primePower_sierksma_sixteen (p k d : ℕ) [Fact p.Prime] (hk : 0<k)
    (f : RealSimplex (Fin ((p^k-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    (p^k)^((p^k-1)*(d+1)) ≤
      16^((p^k-1)*(d+1)) * Nat.factorial (p^k-1) *
        tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f := by
  have hs := manuscript_staircase_le_four_pow p k d (Fact.out : p.Prime).two_le
  calc
    _ ≤ 4^((p^k-1)*(d+1)) * Nat.factorial (p^k-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p k d) *
          tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f :=
      continuous_primePower_sierksma p k d hk f hf
    _ ≤ 4^((p^k-1)*(d+1)) * Nat.factorial (p^k-1) *
        4^((p^k-1)*(d+1)) * tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by rw [show (16:ℕ)=4*4 from rfl,mul_pow]; ring

/-- A direct Sierksma-normalized lower bound for every continuous prime-power
case, with no staircase factor remaining in its statement. -/
theorem continuous_primePower_sierksma_factorial (p k d : ℕ) [Fact p.Prime] (hk : 0<k)
    (f : RealSimplex (Fin ((p^k-1)*(d+1)+1))→Fin d→ℝ) (hf : Continuous f) :
    (Nat.factorial (p^k-1))^d ≤
      16^((p^k-1)*(d+1)) * tverbergPartitionCount ((p^k-1)*(d+1)) (p^k) f := by
  have hfac : Nat.factorial (p^k-1) ≤ (p^k)^(p^k-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hpow : (Nat.factorial (p^k-1))^(d+1) ≤ (p^k)^((p^k-1)*(d+1)) := by
    simpa only [←pow_mul,mul_assoc] using Nat.pow_le_pow_left hfac (d+1)
  have h := hpow.trans (continuous_primePower_sierksma_sixteen p k d hk f hf)
  apply Nat.le_of_mul_le_mul_left (c:=Nat.factorial (p^k-1)) _ (Nat.factorial_pos _)
  simpa only [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h

end AsymptoticSierksma
