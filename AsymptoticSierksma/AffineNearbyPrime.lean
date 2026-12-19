module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic

@[expose] public section
namespace AsymptoticSierksma
/-- Replacing p by r costs at most one factor r for each omitted integer. -/
theorem factorial_preceding_prime_cost {p r : ℕ} (hp : 0 < p) (hpr : p ≤ r) :
    (r-1).factorial ≤ (p-1).factorial*r^(r-p) := by
  have he := Nat.factorial_mul_descFactorial (n:=r-1) (k:=r-p) (by omega)
  rw [show r-1-(r-p)=p-1 from by omega] at he
  rw [← he]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le ..) _))

/-- Finite arithmetic consequence of the displayed affine disk inequality.
Any estimate locating a prime enters only through the explicit gap r-p. -/
theorem affine_factorial_of_disk_inequality {p r d T : ℕ} (hp : 0 < p) (hpr : p ≤ r)
    (hgeom : p^((p-1)*(d+1)) ≤ 4^((p-1)*(d+1)) * (p-1).factorial *
      r.choose p * ((r-1)*(d+1)).choose ((p-1)*(d+1)) * T) :
    (r-1).factorial^d ≤ 4^((p-1)*(d+1)) * 2^(r+(r-1)*(d+1)) * r^((r-p)*d) * T := by
  let F := (p-1).factorial
  let m := (p-1)*(d+1)
  let n := (r-1)*(d+1)
  have hF : F ≤ p^(p-1) := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have h : F^(d+1) ≤ 4^m * F * r.choose p * n.choose m * T :=
    (show F^(d+1) ≤ p^m by dsimp [m]; rw [pow_mul]; exact Nat.pow_le_pow_left hF _).trans hgeom
  have hc : F^d ≤ 4^m * r.choose p * n.choose m * T := by
    apply Nat.le_of_mul_le_mul_left (c:=F) _ (Nat.factorial_pos _)
    simpa only [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h
  have H := Nat.pow_le_pow_left (factorial_preceding_prime_cost hp hpr) d
  rw [mul_pow,←pow_mul] at H
  rw [pow_add]
  calc
    _ ≤ F^d * r^((r-p)*d) := H
    _ ≤ (4^m * 2^r * 2^n * T) * r^((r-p)*d) := by
      apply Nat.mul_le_mul_right
      exact hc.trans (by gcongr <;> apply Nat.choose_le_two_pow)
    _ = _ := by dsimp [m,n]; ring
end AsymptoticSierksma
