module

public import AsymptoticSierksma.SupportRank
public import AsymptoticSierksma.CarryCup
public import AsymptoticSierksma.TopCoboundary

/-! Quantitative support of actual ordered cyclic cochains. -/

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The explicit consecutive-triangle winding cup cochain on actual orbit faces. -/
def carryCupCochain (p k : ℕ) [Fact p.Prime] :
    OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k) :=
  ⟨fun σ => carryCupCoefficient p k σ.colors, by
    intro σ t
    unfold carryCupCoefficient
    apply Finset.prod_congr rfl
    intro i hi
    exact carry_translate p _ _ _ t⟩

@[simp] theorem carryCupCochain_top (p k : ℕ) [Fact p.Prime]
    (c : Fin (2*k+1) → ZMod p) :
    carryCupCochain p k (OrderedJoinFace.top c) = carryCupCoefficient p k c := rfl

/-- Reindexing the genuine tensor space into consecutive pairs. -/
def tensorFinToPairs (p k : ℕ) [Fact p.Prime] :
    ColorTensor (ZMod p) (Fin (2*k)) (ZMod p) ≃ₗ[ZMod p]
      ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) :=
  PiTensorProduct.reindex (ZMod p) (fun _ => ColorQuotient (ZMod p) (ZMod p))
    (pairedPositionEquiv k).symm

@[simp] theorem tensorFinToPairs_wordTensor (p k : ℕ) [Fact p.Prime]
    (w : Fin (2*k) → ZMod p) :
    tensorFinToPairs p k (wordTensor (ZMod p) (Fin (2*k)) (ZMod p) w) =
      wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) (fun ij => w (pairedPositionEquiv k ij)) := by
  simp [tensorFinToPairs, wordTensor, PiTensorProduct.reindex_tprod]

/-- The coordinate permutation respects the actual cyclic tensor action. -/
theorem tensorFinToPairs_translation (p k : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : ColorTensor (ZMod p) (Fin (2*k)) (ZMod p)) :
    tensorFinToPairs p k (colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k)) t z) =
      colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t (tensorFinToPairs p k z) := by
  exact (PiTensorProduct.map_reindex (fun _ => colorTranslation (ZMod p) (ZMod p) t)
    (pairedPositionEquiv k).symm z).symm

/-- Reindexing the actual rooted cup cochain gives exactly the evaluator's
increasing-pair reference, including all repeated-color cases. -/
theorem tensorFinToPairs_root_carryCup (p k : ℕ) [Fact p.Prime] :
    tensorFinToPairs p k (rootedTensor (ZMod p) (ZMod p) (2*k) (carryCupCochain p k)) =
      ∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  rw [rootedTensor_apply, map_sum]
  simp only [map_smul, carryCupCochain_top, tensorFinToPairs_wordTensor]
  let e : ((Fin k × Fin 2) → ZMod p) ≃ (Fin (2*k) → ZMod p) :=
    Equiv.arrowCongr (pairedPositionEquiv k) (Equiv.refl (ZMod p))
  rw [← Equiv.sum_comp e]
  have he (w : (Fin k × Fin 2) → ZMod p) : e w = pairedWordToFin k w := rfl
  simp_rw [he]
  have hw (w : (Fin k × Fin 2) → ZMod p) :
      (fun ij => pairedWordToFin k w (pairedPositionEquiv k ij)) = w := by
    funext ij
    simp [pairedWordToFin]
  simp_rw [hw]
  exact carryCupCoefficient_wordTensor_sum p k 0

/-- A certified evaluator on the ordered nonroot positions, normalized on
the actual rooted winding cup cochain. -/
theorem exists_rooted_carry_evaluator (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin (2*k)) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (rootedTensor (ZMod p) (ZMod p) (2*k) (carryCupCochain p k)) = 1 ∧
      (∀ z, E (∑ t : ZMod p,
        colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k)) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin (2*k)) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_tensor p k hp
  refine ⟨n,E.comp (tensorFinToPairs p k).toLinearMap,hdim,?_,?_,?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tensorFinToPairs_root_carryCup] using href
  · intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum,
      tensorFinToPairs_translation]
    simpa only [map_sum] using hnorm (tensorFinToPairs p k z)
  · intro w
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tensorFinToPairs_wordTensor] using hrank (fun ij => w (pairedPositionEquiv k ij))

/-- Every actual top cochain cohomologous to a nonzero multiple of the
explicit winding cup has the quantitative rooted support required for counting. -/
theorem rooted_carry_support_lower_bound (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    p^(2*k) ≤ 4^(2*k) * (rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin (2*k)) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := exists_rooted_carry_evaluator p k hp
  have hcard : n ≤ (rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card := by
    apply support_card_ge_of_scalar_identity n E
      (wordTensor (ZMod p) (Fin (2*k)) (ZMod p))
      (fun w => u (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w))) hrank η hη
    change E (rootedTensor (ZMod p) (ZMod p) (2*k) u) = η • 1
    obtain ⟨v,hv⟩ := hcohomology
    obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm (ZMod p) (ZMod p) (2*k) (by omega) v
    rw [hv, map_add, map_smul, map_add, map_smul, href, hz, hnorm, add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

/-- The same genuine cochain theorem with the manuscript's literal rational bound. -/
theorem rooted_carry_support_lower_bound_rational (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    ((p : ℚ)/4)^(2*k) ≤
      ((rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card : ℚ) :=
  (nat_rank_bound_iff_rational p (2*k) _).mp
    (rooted_carry_support_lower_bound p k hp hk u η hη hcohomology)

end AsymptoticSierksma
