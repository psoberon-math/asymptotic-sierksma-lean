module
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- A free source action gives unique transport from any orbit representative. -/
theorem smul_transport_unique {G V : Type*} [Group G] [MulAction G V]
    (hfree : ∀ (g : G) (v : V), g • v=v → g=1)
    (v : V) {g h : G} (heq : g • v=h • v) : g=h := by
  have hz : h⁻¹*g=1 := hfree _ v (by simp [mul_smul,heq])
  exact (inv_mul_eq_one.mp hz).symm

/-- Equivariant choice from nonempty allowed sets over a free source action.
Only the source action must be free; the target action is unrestricted. -/
theorem exists_equivariant_choice {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W]
    (hfree : ∀ (g : G) (v : V), g • v=v → g=1)
    (A : V → Set W) (hne : ∀ v, (A v).Nonempty)
    (htransport : ∀ (g : G) (v : V) (w : W), w ∈ A v → g • w ∈ A (g • v)) :
    ∃ f : V → W, (∀ v, f v ∈ A v) ∧ ∀ (g : G) (v : V), f (g • v)=g • f v := by
  classical
  let q : V → MulAction.orbitRel.Quotient G V := fun v => ⟦v⟧
  have hq (g : G) (v : V) : q (g • v)=q v := by
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  have hrep (v : V) : ∃ g : G, g • (q v).out=v := by
    exact MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q v)).symm)
  let move (v : V) : G := Classical.choose (hrep v)
  have hmove (v : V) : move v • (q v).out=v := Classical.choose_spec (hrep v)
  let select (o : MulAction.orbitRel.Quotient G V) : W := Classical.choose (hne o.out)
  have hselect (o : MulAction.orbitRel.Quotient G V) : select o ∈ A o.out :=
    Classical.choose_spec (hne o.out)
  let f (v : V) : W := move v • select (q v)
  refine ⟨f, ?_, ?_⟩
  · intro v
    have h := htransport (move v) (q v).out (select (q v)) (hselect (q v))
    rwa [hmove] at h
  · intro g v
    have hm : move (g • v)=g*move v := by
      apply smul_transport_unique hfree (q v).out
      rw [← hq g v, hmove, mul_smul, hq, hmove]
    simp only [f, hm, hq, mul_smul]

end AsymptoticSierksma
