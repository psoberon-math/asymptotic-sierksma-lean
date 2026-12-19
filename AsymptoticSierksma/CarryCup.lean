module
public import AsymptoticSierksma.RootedWinding
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual consecutive-triangle coefficient of the ordered carry cup power. -/
def carryCupCoefficient (p k : ℕ) (c : Fin (2*k+1) → ZMod p) : ZMod p :=
  ∏ i : Fin k, carry p
    (c ⟨2*i.val, by omega⟩)
    (c ⟨2*i.val+1, by omega⟩)
    (c ⟨2*i.val+2, by omega⟩)

/-- Nonroot colors grouped into their consecutive pairs. -/
def pairOfColors {K : Type*} (k : ℕ) (c : Fin (2*k+1) → K) : Fin k × Fin 2 → K :=
  fun ij => c ⟨2*ij.1.val+ij.2.val+1, by have := ij.1.isLt; have := ij.2.isLt; omega⟩

/-- Delete the first two colors, retaining their shared endpoint as the next root. -/
def colorsDropTwo {K : Type*} {k : ℕ} (c : Fin (2*(k+1)+1) → K) : Fin (2*k+1) → K :=
  fun i => c ⟨i.val+2, by omega⟩

theorem carryCupCoefficient_succ (p k : ℕ) (c : Fin (2*(k+1)+1) → ZMod p) :
    carryCupCoefficient p (k+1) c =
      carry p (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) *
      carryCupCoefficient p k (colorsDropTwo c) := by
  unfold carryCupCoefficient
  rw [Fin.prod_univ_succ]
  congr 1

/-- The independently written consecutive-triangle product agrees with the
recursive ordered cup coefficient used in the backwards color summation. -/
theorem carryCupCoefficient_eq_rooted (p k : ℕ) (c : Fin (2*k+1) → ZMod p) :
    carryCupCoefficient p k c = rootedCarryProduct p k (c 0) (pairOfColors k c) := by
  induction k with
  | zero => simp [carryCupCoefficient, rootedCarryProduct]
  | succ k ih =>
    rw [carryCupCoefficient_succ, rootedCarryProduct]
    change carry p (c ⟨0,_⟩) (c ⟨1,_⟩) (c ⟨2,_⟩) * _ =
      carry p (c ⟨0,_⟩) (c ⟨1,_⟩) (c ⟨2,_⟩) * _
    congr 1
    rw [ih]
    congr 1
    funext ij
    dsimp [pairOfColors, colorsDropTwo]
    congr 1
    apply Fin.ext
    simp
    omega

/-- Consecutive pairing of the nonroot ordered positions. -/
def pairedPositionEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

@[simp]
theorem pairedPositionEquiv_val (k : ℕ) (i : Fin k × Fin 2) :
    (pairedPositionEquiv k i).val = 2*i.1.val+i.2.val := by
  simp [pairedPositionEquiv, finProdFinEquiv, Nat.add_comm]

/-- An ordered nonroot word obtained from its paired presentation. -/
def pairedWordToFin {K : Type*} (k : ℕ) (w : Fin k × Fin 2 → K) : Fin (2*k) → K :=
  fun j => w ((pairedPositionEquiv k).symm j)

@[simp]
theorem pairOfColors_cons_pairedWord {K : Type*} (k : ℕ) (u : K) (w : Fin k × Fin 2 → K) :
    pairOfColors k (Fin.cons u (pairedWordToFin k w)) = w := by
  funext ij
  dsimp only [pairOfColors]
  have he : (⟨2*ij.1.val+ij.2.val+1,by have := ij.1.isLt; have := ij.2.isLt; omega⟩ : Fin (2*k+1)) =
      (pairedPositionEquiv k ij).succ := by
    apply Fin.ext
    simp
  rw [he, Fin.cons_succ]
  simp [pairedWordToFin]

/-- The actual ordered consecutive-triangle coefficient at a rooted word. -/
theorem carryCupCoefficient_rootedWord (p k : ℕ) (u : ZMod p)
    (w : Fin k × Fin 2 → ZMod p) :
    carryCupCoefficient p k (Fin.cons u (pairedWordToFin k w)) =
      rootedCarryProduct p k u w := by
  rw [carryCupCoefficient_eq_rooted, Fin.cons_zero, pairOfColors_cons_pairedWord]

/-- The root of the explicitly ordered carry cup coefficient is the exact
increasing-pair reference used by the certified evaluator. -/
theorem carryCupCoefficient_wordTensor_sum (p k : ℕ) [Fact p.Prime] (u : ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p,
      carryCupCoefficient p k (Fin.cons u (pairedWordToFin k w)) •
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
    ∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  simp_rw [carryCupCoefficient_rootedWord]
  exact rootedCarryProduct_wordTensor p k u

end AsymptoticSierksma
