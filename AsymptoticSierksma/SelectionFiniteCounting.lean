module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

def eventFiberEquiv {Ω Y : Type*} (f : Ω → Y) (P : Y → Prop) :
    {ω // P (f ω)} ≃ (Σ y : {y // P y}, {ω // f ω=y.val}) where
  toFun ω := ⟨⟨f ω.val,ω.property⟩,⟨ω.val,rfl⟩⟩
  invFun y := ⟨y.2.val,by rw [y.2.property]; exact y.1.property⟩
  left_inv ω := rfl
  right_inv y := by rcases y with ⟨⟨y,hy⟩,⟨ω,hω⟩⟩; cases hω; rfl

/-- Equal finite fibers give the exact uniform pushforward law. -/
theorem uniform_fiber_event_card {Ω Y : Type*} [Fintype Ω] [Fintype Y] [Nonempty Y]
    (f : Ω → Y) (hf : ∀y z,Nat.card {ω // f ω=y}=Nat.card {ω // f ω=z})
    (P : Y → Prop) :
    Fintype.card {ω // P (f ω)} * Fintype.card Y =
      Fintype.card {y // P y} * Fintype.card Ω := by
  classical
  have hf : ∀y z,Fintype.card {ω // f ω=y}=Fintype.card {ω // f ω=z} := by
    simpa only [Nat.card_eq_fintype_card] using hf
  let y₀ : Y := Classical.choice inferInstance
  have htotal : Fintype.card Ω=Fintype.card Y * Fintype.card {ω // f ω=y₀} := by
    rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
    simp_rw [hf _ y₀]
    simp
  have hevent : Fintype.card {ω // P (f ω)}=
      Fintype.card {y // P y} * Fintype.card {ω // f ω=y₀} := by
    rw [Fintype.card_congr (eventFiberEquiv f P),Fintype.card_sigma]
    simp_rw [hf _ y₀]
    simp
  rw [htotal,hevent]
  ring

/-- A finite coupling with uniform output and pointwise event inclusion gives
exact domination of the two uniform fractions, with no asymptotic error. -/
theorem uniform_coupling_card_le {X R Y : Type*}
    [Fintype X] [Fintype R] [Fintype Y] [Nonempty R] [Nonempty Y]
    (f : X × R → Y)
    (hf : ∀y z,Nat.card {ω // f ω=y}=Nat.card {ω // f ω=z})
    (P : X → Prop) (Q : Y → Prop) (hPQ : ∀x r,P x → Q (f (x,r))) :
    Fintype.card {x // P x} * Fintype.card Y ≤
      Fintype.card X * Fintype.card {y // Q y} := by
  classical
  have hle : Fintype.card {ω : X × R // P ω.1} ≤ Fintype.card {ω // Q (f ω)} :=
    Fintype.card_le_of_injective
      (fun ω => ⟨ω.val,hPQ ω.val.1 ω.val.2 ω.property⟩)
      (by intro a b h; exact Subtype.ext (congrArg (fun v : {ω // Q (f ω)} => v.val) h))
  have hleft : Fintype.card {ω : X × R // P ω.1}=Fintype.card {x // P x}*Fintype.card R := by
    let e : {ω : X × R // P ω.1} ≃ {x // P x} × R :=
      { toFun := fun ω => (⟨ω.val.1,ω.property⟩,ω.val.2)
        invFun := fun v => ⟨(v.1.val,v.2),v.1.property⟩
        left_inv := fun ω => rfl
        right_inv := fun v => rfl }
    rw [Fintype.card_congr e,Fintype.card_prod]
  have hu := uniform_fiber_event_card f hf Q
  rw [Fintype.card_prod] at hu
  have hmul := Nat.mul_le_mul_right (Fintype.card Y) hle
  rw [hleft,hu] at hmul
  have hpos : 0<Fintype.card R := Fintype.card_pos
  nlinarith

end AsymptoticSierksma
