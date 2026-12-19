module
public import AsymptoticSierksma.AffineBoundedDefinitions
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Distinct copies of the standard affine simplex corners, with one extra
label at its barycenter. Dropping coordinate zero gives the chart in real
coordinate space. -/
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

def clusterPoints (d s : ℕ) : Option (Fin (d+1) × Fin s) → Fin d → ℝ
  | none => fun _ => ((d+1 : ℕ) : ℝ)⁻¹
  | some (i, _) => fun k => if i = k.succ then 1 else 0

def ClusterPattern {d s : ℕ} (w : Option (Fin (d+1) × Fin s) → Option (Fin s)) : Prop :=
  ∀ i, Function.Injective (fun j => w (some (i,j))) ∧ ∀ j, w (some (i,j)) ≠ w none

def clusterLabelEquiv (d s : ℕ) : Option (Fin (d+1) × Fin s) ≃ Fin (s*(d+1)+1) :=
  (Equiv.optionCongr ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans (finSuccEquiv _).symm

@[simp] theorem clusterLabelEquiv_none (d s : ℕ) : clusterLabelEquiv d s none = 0 := by
  simp [clusterLabelEquiv]

@[simp] theorem clusterLabelEquiv_symm_zero (d s : ℕ) : (clusterLabelEquiv d s).symm 0 = none := by
  exact (clusterLabelEquiv d s).symm_apply_eq.mpr (clusterLabelEquiv_none d s).symm

def clusterConfiguration (d r : ℕ) : Fin ((r-1)*(d+1)+1) → Fin d → ℝ :=
  fun i => clusterPoints d (r-1) ((clusterLabelEquiv d (r-1)).symm i)

end AsymptoticSierksma
