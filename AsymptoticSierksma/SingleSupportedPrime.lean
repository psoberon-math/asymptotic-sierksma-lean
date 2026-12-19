module
public import AsymptoticSierksma.ShiftedCarryCup
public import AsymptoticSierksma.CountingBridge
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The conventional top-degree differential agrees with any displayed
predecessor degree after the unique degree transport. -/
theorem topCoboundary_degreeEquiv (F H : Type*) [Field F] [AddCommGroup H]
    (b q : ℕ) (hb : 0<b) (h : q+1=b) (v : OrderedJoinCochain F H b q) :
    topCoboundary F H b hb (cochainDegreeEquiv F H b (by omega : q=b-1) v) =
      cochainDegreeEquiv F H b h (joinCoboundary F H b q v) := by
  subst b
  rfl

/-- Independent position shifts commute with the actual top coboundary. -/
theorem positionShiftCochain_topCoboundary (F H : Type*) [Field F] [AddCommGroup H]
    (b : ℕ) (hb : 0<b) (s : Fin (b+1) → H) (v : OrderedJoinCochain F H b (b-1)) :
    positionShiftCochain F H b b s (topCoboundary F H b hb v) =
      topCoboundary F H b hb (positionShiftCochain F H b (b-1) s v) := by
  unfold topCoboundary
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    positionShiftCochain_degreeEquiv,positionShiftCochain_coboundary]

/-- The shifted reference is cohomologous to the original by an actual
explicitly constructed top-degree primitive. -/
theorem positionShift_carryCup_exists_primitive (p k : ℕ) [Fact p.Prime] (hk : 0<k)
    (h : Fin (2*k+1) → ZMod p) :
    ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) h (carryCupCochain p k) =
        carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (by omega) v := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨cochainDegreeEquiv (ZMod p) (ZMod p) (2*(k+1))
      (by omega : 2*k+1=2*(k+1)-1) (shiftedCarryCupPrimitive p k h), ?_⟩
    rw [topCoboundary_degreeEquiv (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) (by omega)
      (by omega : 2*k+1+1=2*(k+1))]
    have hh := positionShift_carryCup_sub_eq_coboundary p k h
    simpa only [cochainDegreeEquiv_refl,LinearEquiv.refl_apply,add_comm] using (sub_eq_iff_eq_add.mp hh)

/-- One genuine supported representative suffices for the prime bound.
The entire independent-shift family and all its coboundary corrections are
derived here from actual position pullbacks and the least-lift carry primitive. -/
theorem prime_partition_count_of_supported_cochain (p k : ℕ) [Fact p.Prime]
    (hp : 2<p) (hk : 0<k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (by omega) v)
    (hsupport : ∀ w : Fin (2*k) → ZMod p,
      u (OrderedJoinFace.top (Fin.cons 0 w)) ≠ 0 →
        SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 w)) :
    ((p : ℚ)/4)^(2*k) ≤ (Nat.factorial (p-1) : ℚ) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card := by
  obtain ⟨v,hv⟩ := hcohomology
  apply prime_partition_count_of_supported_cochains p k hp hk f
    (fun t => positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) (Fin.cons 0 t) u)
    (fun _ => η) (fun _ => hη)
  · intro t
    obtain ⟨r,hr⟩ := positionShift_carryCup_exists_primitive p k hk (Fin.cons 0 t)
    refine ⟨η • r + positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k-1) (Fin.cons 0 t) v, ?_⟩
    rw [hv,map_add,map_smul,positionShiftCochain_topCoboundary,hr]
    rw [smul_add,map_add,map_smul]
    abel
  · intro t w hw
    rw [positionShiftCochain_rooted_top] at hw
    exact hsupport (w+t) hw

end AsymptoticSierksma
