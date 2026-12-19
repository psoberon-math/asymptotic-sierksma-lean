module

public import AsymptoticSierksma.ProductEvaluation
public import AsymptoticSierksma.RootedSupport

/-! A common quantitative evaluator on products of rooted cyclic factors. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I] (k : I → ℕ)

/-- The actual product of rooted cyclic tensor spaces. -/
abbrev RootedProductSpace := ⨂[ZMod p] i, ColorTensor (ZMod p) (Fin (2*k i)) (ZMod p)

/-- The reference is the tensor product of the roots of the explicit winding cups. -/
def rootedProductReference : RootedProductSpace p k :=
  PiTensorProduct.tprod (ZMod p) (fun i =>
    rootedTensor (ZMod p) (ZMod p) (2*k i) (carryCupCochain p (k i)))

/-- A product word uses the original color vector in each factor position. -/
def rootedProductWord (w : ∀ i, Fin (2*k i) → ZMod p) : RootedProductSpace p k :=
  PiTensorProduct.tprod (ZMod p) (fun i => wordTensor (ZMod p) (Fin (2*k i)) (ZMod p) (w i))

/-- The exact partial-norm error submodule in the manuscript. -/
def rootedProductErrors : Submodule (ZMod p) (RootedProductSpace p k) :=
  ⨆ i, LinearMap.range (tensorPartialMap i
    (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k i)) t))

/-- All factor evaluators combine into one matrix evaluation with the product
rank scale. Every arbitrary partial-norm error vanishes under this same map. -/
theorem exists_rooted_product_evaluator (hp : 2 < p) :
    ∃ (n : ℕ) (E : RootedProductSpace p k →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)),
      p^(∑ i, 2*k i) ≤ 4^(∑ i, 2*k i)*n ∧
      E (rootedProductReference p k) = 1 ∧
      rootedProductErrors p k ≤ LinearMap.ker E ∧
      (∀ w, (E (rootedProductWord p k w)).rank ≤ 1) := by
  classical
  choose d E hd href hnorm hrank using fun i => exists_rooted_carry_evaluator p (k i) hp
  let J := ∀ i, Fin (d i)
  let e := Fintype.equivFin J
  let reindex := (Matrix.reindexLinearEquiv (ZMod p) (ZMod p) e e).toLinearMap
  let L := reindex.comp (productMatrixEvaluation E)
  refine ⟨Fintype.card J,L,?_,?_,?_,?_⟩
  · have h := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => hd i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      J, Fintype.card_pi, Fintype.card_fin] using h
  · change reindex (productMatrixEvaluation E (rootedProductReference p k)) = 1
    rw [rootedProductReference, productMatrixEvaluation_reference E _ href]
    exact Matrix.reindexLinearEquiv_one (ZMod p) (ZMod p) e
  · have hn (i : I) : (E i).comp
        (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k i)) t) = 0 := by
      apply LinearMap.ext
      intro z
      simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.zero_apply] using hnorm i z
    have hker := productMatrixEvaluation_partialNorm_kernel E _ hn
    intro z hz
    have he := hker hz
    change productMatrixEvaluation E z = 0 at he
    change reindex (productMatrixEvaluation E z) = 0
    rw [he, map_zero]
  · intro w
    change (Matrix.reindex e e (productMatrixEvaluation E (rootedProductWord p k w))).rank ≤ 1
    rw [Matrix.rank_reindex]
    exact productMatrixEvaluation_word_rank E _ (fun i => hrank i (w i))

/-- The product support bound holds for any finite expansion whose difference
from the reference lies in the true sum of partial-norm images. -/
theorem rooted_product_support_lower_bound {Q : Type*} [Fintype Q] (hp : 2 < p)
    (word : Q → (∀ i, Fin (2*k i) → ZMod p)) (c : Q → ZMod p)
    (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z ∈ rootedProductErrors p k,
      (∑ q, c q • rootedProductWord p k (word q)) = η • rootedProductReference p k + z) :
    p^(∑ i, 2*k i) ≤ 4^(∑ i, 2*k i) * (coefficientSupport c).card := by
  letI : AddCommGroup (RootedProductSpace p k) := Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hkill,hrank⟩ := exists_rooted_product_evaluator p k hp
  have hcard : n ≤ (coefficientSupport c).card := by
    apply support_card_ge_of_scalar_identity n E (fun q => rootedProductWord p k (word q)) c
      (fun q => hrank (word q)) η hη
    obtain ⟨z,hz,he⟩ := herror
    have hz' : E z = 0 := hkill hz
    rw [he, map_add, map_smul, href, hz', add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

end AsymptoticSierksma
