module
public import AsymptoticSierksma.AffineDiskCritical
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Both positive factor counts can be exposed as successors, with the
moving and fixed geometry using precisely these predecessor parameters. -/
theorem affineDisk_positive_parameters (a r d : ℕ) (ha : 0<a) (hr : 2*a+1<r) :
    ∃n q,affineDiskMovingFactors a d=n+1 ∧ affineDiskFixedFactors a r d=q+1 ∧
      2*(n+1)+(q+1)=(r-1)*(d+1) := by
  have hM := affineDiskMovingFactors_pos a d ha
  have hQ := affineDiskFixedFactors_pos a r d hr
  refine ⟨affineDiskMovingFactors a d-1,affineDiskFixedFactors a r d-1,by omega,by omega,?_⟩
  have h := affineDisk_critical_dimension a r d (le_of_lt hr)
  omega

/-- The final counting wrapper consumes the geometric primitive exactly in
the positive-factor dimensions `2*(n+1)` and `q+1` used by the mixed chart
argument. All critical-dimension transports are discharged here. -/
theorem affineDisk_count_of_positive_grid_primitives (a r d : ℕ)
    [Fact (2*a+1).Prime] [NeZero r] (ha : 0<a) (hpr : 2*a+1≤r)
    (hrelative : ∀n q,2*a+1<r →affineDiskMovingFactors a d=n+1 →
      affineDiskFixedFactors a r d=q+1 →
      ∀x : Fin (2*(n+1)+(q+1)+1)→Fin d→ℝ,
        (∀w,SuccessfulColoring _ (Fin r) (affineSimplexMap x) w→ColoringBlocksBounded (d+1) w)→
        (∀z : DeletedJoin _ (Fin r),(∃i,∀c,z.val.val (i,c)=0)→
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
        AffineDiskGridBadPrimitive r (2*a+1) d (n+1) (q+1) x)
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
      r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  apply affineDisk_count_of_grid_bad_primitives a r d ha hpr
  intro hr
  obtain ⟨n,q,hM,hQ,_⟩ := affineDisk_positive_parameters a r d ha hr
  have h := hrelative n q hr hM hQ
  rw [←hM,←hQ] at h
  exact h

/-- Conversion from the odd-prime parametrization used by the moving charts
to the literal arbitrary-prime statement in the independent challenge. -/
theorem affine_all_r_of_odd_parameters
    (hbound : ∀a r d,[Fact (2*a+1).Prime] → [NeZero r] → 0<a →2*a+1≤r →
      ∀x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ,
      (2*a+1)^(((2*a+1)-1)*(d+1))≤4^(((2*a+1)-1)*(d+1))*((2*a+1)-1).factorial*
        r.choose (2*a+1)*((r-1)*(d+1)).choose (((2*a+1)-1)*(d+1))*
          tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x))
    (r p d : ℕ) [Fact p.Prime] [NeZero r] (hp : 2<p) (hpr : p≤r)
    (x : Fin ((r-1)*(d+1)+1)→Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : p=2*a+1 := by omega
  subst p
  exact hbound a r d (by omega) hpr x

end AsymptoticSierksma
