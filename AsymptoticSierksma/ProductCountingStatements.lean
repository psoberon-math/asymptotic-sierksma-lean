module
public import AsymptoticSierksma.BinaryCounting
public import AsymptoticSierksma.ProductDifferential
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The explicit signed deletion formula on an actual product top cell. -/
def signedProductDeletion (F H : Type*) [Field F] [AddCommGroup H]
    (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0<n i)
    (v : ∀i,ProductJoinCochain F H (Fin m) n (productDeficientDegree (Fin m) n i))
    (σ : ProductJoinCell n n H) : F :=
  ∑ i : Fin m, ∑ j : Fin (n i+1),
    (-1:F)^((∑ l : Fin m,if l < i then n l else 0)+j.val) *
      v i (productDeleteTopCell H (Fin m) n hn σ i j)

/-- Rooting the genuine signed deletion formula puts arbitrary product-cell
coboundaries in the exact sum of partial cyclic norm images. -/
theorem signedProductDeletion_root_mem (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (m : ℕ) (n : Fin m→ℕ) (hn : ∀i,0<n i)
    (v : ∀i,ProductJoinCochain F H (Fin m) n (productDeficientDegree (Fin m) n i)) :
    (∑ w : ∀i,Fin (n i)→H,
      signedProductDeletion F H m n hn v (fun i=>OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
        PiTensorProduct.tprod F (fun i=>wordTensor F (Fin (n i)) H (w i))) ∈
      productRootErrors F H (Fin m) n := by
  simpa only [productRoot_apply,productTopCoboundary_apply,signedProductDeletion] using
    productRoot_coboundary_mem_errors F H m n hn v

/-- The complete odd-prime count with its remaining bridge displayed
coefficient by coefficient on actual rooted product cells. The right-hand
error is the genuine signed deletion of arbitrary invariant product cochains. -/
theorem odd_staircase_count_from_signed_cells (p m : ℕ) [Fact p.Prime]
    (k : Fin m→ℕ) (hp : 2<p) (hk : ∀i,0<k i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,2*k i)+1))→D)
    (A : OrderedJoinCochain (ZMod p) (Fin m→ZMod p) (∑ i,2*k i) (∑ i,2*k i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,2*k i)+1)) (Fin m→ZMod p) f c)
    (η : (Fin (∑ i,2*k i)→(Fin m→ZMod p))→ZMod p) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j=>2*k j) (productDeficientDegree (Fin m) (fun j=>2*k j) i),
      ∀w:∀i,Fin (2*k i)→ZMod p,
        (∑ path : StaircaseWord (fun i=>2*k i),staircaseShiftCoefficient p k A t (path,w)) =
          η t * (∏ i,carryCupCoefficient p (k i) (Fin.cons 0 (w i))) +
            signedProductDeletion (ZMod p) (ZMod p) m (fun i=>2*k i)
              (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
                (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod p) (w i)))) :
    (p^m)^(∑ i,2*k i) ≤
      4^(∑ i,2*k i) * Nat.multinomial Finset.univ (fun i=>2*k i) * Nat.factorial (p^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,2*k i)+1)) (0:Fin m→ZMod p)
          (SuccessfulColoring (Fin ((∑ i,2*k i)+1)) (Fin m→ZMod p) f)).card := by
  have h := staircase_partition_count_cleared p k hp f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod p) (ZMod p) m (fun i=>2*k i)
      (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    refine ⟨productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i) δv,?_,?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod p) (ZMod p) m (fun i=>2*k i)
        (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) v
    · rw [←productRoot_shiftedStaircase]
      have he : productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
          (shiftedStaircaseProductCochain p k A t) =
          productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
            (η t • productCarryCochain p k + δv) := by
        rw [productRoot_apply,productRoot_apply]
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        rw [shiftedStaircaseProductCochain_rooted]
        trans (∑ path : StaircaseWord (fun i=>2*k i),staircaseShiftCoefficient p k A t (path,w))
        · apply Finset.sum_congr
          · ext path; simp
          · intro path hpath; rfl
        rw [hv w]
        simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
          productCarryCochain,productCochainEquiv_tprod,carryCupCochain,OrderedJoinFace.top,
          δv,productTopCoboundary_apply,signedProductDeletion]
      rw [he,map_add,map_smul,productRoot_productCarryCochain])
  simpa only [Fintype.card_fin] using h

/-- The binary count with the same explicit genuine deletion bridge, for
arbitrary positive factor dimensions and with the stronger factor `2^N`. -/
theorem binary_staircase_count_from_signed_cells (m : ℕ)
    (n : Fin m→ℕ) (hn : ∀i,0<n i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1))→D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(Fin m→ZMod 2))→ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        n (productDeficientDegree (Fin m) n i),
      ∀w:∀i,Fin (n i)→ZMod 2,
        (∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w)) =
          η t * (∏ i,signCupCoefficient (n i) (Fin.cons 0 (w i))) +
            signedProductDeletion (ZMod 2) (ZMod 2) m n hn v
              (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod 2) (w i)))) :
    (2^m)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n * Nat.factorial (2^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:Fin m→ZMod 2)
          (SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ZMod 2) f)).card := by
  have h := binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    let δv := productTopCoboundary (ZMod 2) (ZMod 2) m n hn v
    refine ⟨productRoot (ZMod 2) (ZMod 2) (Fin m) n δv,?_,?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod 2) (ZMod 2) m n hn v
    · rw [←productRoot_shiftedBinary]
      have he : productRoot (ZMod 2) (ZMod 2) (Fin m) n (shiftedBinaryProductCochain n A t) =
          productRoot (ZMod 2) (ZMod 2) (Fin m) n (η t • productSignCochain n + δv) := by
        rw [productRoot_apply,productRoot_apply]
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        rw [shiftedBinaryProductCochain_rooted]
        trans (∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w))
        · apply Finset.sum_congr
          · ext path; simp
          · intro path hpath; rfl
        rw [hv w]
        simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
          productSignCochain,productCochainEquiv_tprod,signCupCochain,OrderedJoinFace.top,
          δv,productTopCoboundary_apply,signedProductDeletion]
      rw [he,map_add,map_smul,productRoot_productSignCochain])
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
