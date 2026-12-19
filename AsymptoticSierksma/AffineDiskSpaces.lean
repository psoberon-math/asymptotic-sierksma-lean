module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! The actual Euclidean reduced and fixed targets of the affine cyclic test map. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reduced color arrays, with one zero-sum equation in every coordinate block. -/
def affineEuclideanReducedSpace (C J : Type*) [Fintype C] [Fintype J] :
    Submodule ℝ (EuclideanSpace ℝ (C×J)) where
  carrier := {v | ∀j,∑c,v (c,j)=0}
  zero_mem' := by intro j;simp
  add_mem' := by
    intro u v hu hv j
    simpa only [PiLp.add_apply,Finset.sum_add_distrib,hu j,hv j,add_zero]
  smul_mem' := by
    intro a v hv j
    simpa only [PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,hv j,mul_zero]

/-- Fixed vectors for translation of the moving colors. Fixed colors are
indexed by F; the moving coordinates are constant, and every block has sum zero. -/
def affineEuclideanFixedSpace (C F J : Type*) [Fintype C] [Fintype F] [Fintype J] :
    Submodule ℝ (EuclideanSpace ℝ ((C⊕F)×J)) where
  carrier := {v | (∀j,∑c,v (c,j)=0) ∧ ∀a b j,v (Sum.inl a,j)=v (Sum.inl b,j)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro u v hu hv
    constructor
    · intro j
      simpa only [PiLp.add_apply,Finset.sum_add_distrib,hu.1 j,hv.1 j,add_zero]
    · intro a b j
      simp only [PiLp.add_apply,hu.2 a b j,hv.2 a b j]
  smul_mem' := by
    intro a v hv
    constructor
    · intro j
      simpa only [PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,hv.1 j,mul_zero]
    · intro b c j
      simp only [PiLp.smul_apply,hv.2 b c j]

end AsymptoticSierksma
