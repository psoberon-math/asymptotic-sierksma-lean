module
public import AsymptoticSierksma.ListCarryCochains
public import Mathlib.Algebra.Group.Action.Defs
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem carryCupCoefficient_translate (p k : ℕ) (c : Fin (2*k+1) → ZMod p) (t : ZMod p) :
    carryCupCoefficient p k (fun i => c i+t) = carryCupCoefficient p k c := by
  unfold carryCupCoefficient
  apply Finset.prod_congr rfl
  intro i hi
  exact carry_translate p _ _ _ t

/-- The explicit tuple primitive is invariant when both choices of labels
translate together. -/
theorem carryPowerCorrection_translate (p k : ℕ)
    (a b : Fin (2*k+2) → ZMod p) (t : ZMod p) :
    carryPowerCorrection p k (fun i => a i+t) (fun i => b i+t) = carryPowerCorrection p k a b := by
  induction k with
  | zero => exact carryCorrection_translate p _ _ _ _ t
  | succ k ih =>
    simp only [carryPowerCorrection,carryCorrection_translate,carry_translate]
    apply congrArg₂ (·+·)
    · congr 1
      exact carryCupCoefficient_translate p (k+1) (tupleSegment b 1 (2*(k+1)) (by omega)) t
    · congr 1
      exact ih (tupleSegment a 2 (2*k+1) (by omega)) (tupleSegment b 2 (2*k+1) (by omega))

/-- Pullback along a vertex map respects the carry list cochain whenever
its labels agree up to one common translation. -/
theorem listCarryCochain_map {V W : Type*} (p k : ℕ)
    (a : V → ZMod p) (b : W → ZMod p) (f : V → W) (t : ZMod p)
    (h : ∀ v, b (f v)=a v+t) (l : List V) :
    listCarryCochain p k b (l.map f) = listCarryCochain p k a l := by
  by_cases hl : l.length=2*k+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply,h]
    exact carryCupCoefficient_translate p k _ t
  · simp [listCarryCochain,tupleListCochain,hl]

/-- The actual least-lift primitive descends to invariant orbit cochains
under a simultaneous equivariant change of both label functions. -/
theorem listCarryPrimitive_map {V W : Type*} (p k : ℕ)
    (a a' : V → ZMod p) (b b' : W → ZMod p) (f : V → W) (t : ZMod p)
    (ha : ∀ v, b (f v)=a v+t) (hb : ∀ v, b' (f v)=a' v+t) (l : List V) :
    listCarryPrimitive p k b b' (l.map f) = listCarryPrimitive p k a a' l := by
  by_cases hl : l.length=2*k+2
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listCarryPrimitive,tupleListCochain_ofFn,Function.comp_apply,ha,hb]
    exact carryPowerCorrection_translate p k _ _ t
  · simp [listCarryPrimitive,tupleListCochain,hl]

/-- Arbitrary equivariant vertex labels define an invariant carry list cochain. -/
theorem listCarryCochain_equivariant {G V : Type*} [AddGroup G] [AddAction G V]
    (p k : ℕ) (χ : G →+ ZMod p) (a : V → ZMod p)
    (ha : ∀ g v, a (g +ᵥ v)=a v+χ g) (g : G) (l : List V) :
    listCarryCochain p k a (l.map (fun v => g +ᵥ v)) = listCarryCochain p k a l :=
  listCarryCochain_map p k a a _ (χ g) (ha g) l

/-- The naturality primitive is itself an actual invariant list cochain
for arbitrary equivariant vertex labels through the same character. -/
theorem listCarryPrimitive_equivariant {G V : Type*} [AddGroup G] [AddAction G V]
    (p k : ℕ) (χ : G →+ ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v, a (g +ᵥ v)=a v+χ g) (hb : ∀ g v, b (g +ᵥ v)=b v+χ g)
    (g : G) (l : List V) :
    listCarryPrimitive p k a b (l.map (fun v => g +ᵥ v)) = listCarryPrimitive p k a b l :=
  listCarryPrimitive_map p k a b a b _ (χ g) (ha g) (hb g) l

end AsymptoticSierksma
