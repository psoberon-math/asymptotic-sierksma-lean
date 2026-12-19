module
public import AsymptoticSierksma.BinaryProduct
public import AsymptoticSierksma.StaircaseCochainBridge
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {I : Type*} [Fintype I] [LinearOrder I] (n : I → ℕ)

/-- Actual binary staircase terms, with arbitrary factor degrees. -/
abbrev BinaryStaircaseTerm := StaircaseWord n × (∀ i, Fin (n i) → ZMod 2)

theorem card_binaryStaircaseTerm : Fintype.card (BinaryStaircaseTerm n) =
    Nat.multinomial Finset.univ n * 2^(∑ i,n i) := by
  simp only [BinaryStaircaseTerm,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    ZMod.card,card_staircaseWord,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

def binaryStaircaseWord (q : BinaryStaircaseTerm n) : Fin (∑ i,n i) → (I → ZMod 2) :=
  fun t i => Fin.cons (α:=fun _ : Fin (n i+1)=>ZMod 2) 0 (q.2 i) (staircaseVertex q.1 t.succ i)

theorem binaryStaircaseWord_cons (q : BinaryStaircaseTerm n) :
    Fin.cons (α:=fun _ : Fin ((∑ i,n i)+1)=>I→ZMod 2) 0 (binaryStaircaseWord n q) =
      fun t i => Fin.cons (α:=fun _ : Fin (n i+1)=>ZMod 2) 0 (q.2 i) (staircaseVertex q.1 t i) := by
  funext t i
  cases t using Fin.cases with
  | zero => simp
  | succ t => rfl

def binaryStaircaseCoefficient
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ZMod 2)) (q : BinaryStaircaseTerm n) : ZMod 2 :=
  (staircaseSign q.1 : ZMod 2) *
    A (OrderedJoinFace.top (Fin.cons 0 (binaryStaircaseWord n q+t)))

def binaryStaircaseRoot
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ZMod 2)) : BinaryProductSpace n :=
  ∑ q : BinaryStaircaseTerm n, binaryStaircaseCoefficient n A t q • binaryProductWord n q.2

/-- Exact binary finite count. The one-dimensional evaluator gives a stronger
factor `2^N` than the requested uniform factor `4^N`. -/
theorem binary_staircase_partition_count_of_norm_bridge {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1)) → D)
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀ c,A (OrderedJoinFace.top c)≠0 →
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(I→ZMod 2))→ZMod 2) (hη : ∀ t,η t≠0)
    (hbridge : ∀ t,∃ z∈productRootErrors (ZMod 2) (ZMod 2) I n,
      binaryStaircaseRoot n A t = η t • binaryProductReference n + z) :
    (2^Fintype.card I)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n *
        Nat.factorial (2^Fintype.card I-1) *
          (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:I→ZMod 2)
            (SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ZMod 2) f)).card := by
  letI : AddCommGroup (BinaryProductSpace n) := Module.addCommMonoidToAddCommGroup (ZMod 2)
  have h := evaluated_shift_partition_count (∑ i,n i) 1 f (binaryProductEvaluation n)
    (fun q : BinaryStaircaseTerm n => binaryProductWord n q.2)
    (fun q => binaryProductEvaluation_word_rank n q.2)
    (binaryStaircaseWord n) (binaryStaircaseCoefficient n A) η hη (by
      intro t
      obtain ⟨z,hz,he⟩ := hbridge t
      have hz' : binaryProductEvaluation n z = 0 := binaryProductEvaluation_errors n hz
      rw [show (∑ q : BinaryStaircaseTerm n,
        binaryStaircaseCoefficient n A t q • binaryProductWord n q.2) =
          binaryStaircaseRoot n A t from rfl, he,map_add,map_smul,
          binaryProductEvaluation_reference,hz',add_zero]) (by
      intro t q hq
      exact hsupport _ (mul_ne_zero_iff.mp hq).2)
  rw [card_binaryStaircaseTerm] at h
  simpa only [Fintype.card_fun,ZMod.card,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using h

/-- The same bound in the uniform `4^N` form used for all primes. -/
theorem binary_staircase_partition_count_uniform {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1)) → D)
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀ c,A (OrderedJoinFace.top c)≠0 →
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(I→ZMod 2))→ZMod 2) (hη : ∀ t,η t≠0)
    (hbridge : ∀ t,∃ z∈productRootErrors (ZMod 2) (ZMod 2) I n,
      binaryStaircaseRoot n A t = η t • binaryProductReference n + z) :
    (2^Fintype.card I)^(∑ i,n i) ≤
      4^(∑ i,n i) * Nat.multinomial Finset.univ n *
        Nat.factorial (2^Fintype.card I-1) *
          (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:I→ZMod 2)
            (SuccessfulColoring (Fin ((∑ i,n i)+1)) (I→ZMod 2) f)).card := by
  apply (binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη hbridge).trans
  gcongr
  norm_num

/-- The binary signed pullback of the actual independently shifted original cochain. -/
def shiftedBinaryProductCochain
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ZMod 2)) : ProductJoinCochain (ZMod 2) (ZMod 2) I n n :=
  staircaseProductPullback (ZMod 2) (ZMod 2) n n
    (positionShiftCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i) (Fin.cons 0 t) A)

theorem shiftedBinaryProductCochain_rooted
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ZMod 2)) (w : ∀ i,Fin (n i)→ZMod 2) :
    shiftedBinaryProductCochain n A t
      (fun i=>OrderedJoinFace.top (Fin.cons (0:ZMod 2) (w i))) =
      ∑ path : StaircaseWord n,binaryStaircaseCoefficient n A t (path,w) := by
  unfold shiftedBinaryProductCochain
  rw [staircaseProductPullback_apply]
  apply Finset.sum_congr rfl
  intro path hpath
  rw [staircaseCell_top,OrderedProductFace.staircase_toJoin,
    ← binaryStaircaseWord_cons n (path,w),positionShiftCochain_rooted_top]
  rfl

theorem productRoot_shiftedBinary
    (A : OrderedJoinCochain (ZMod 2) (I→ZMod 2) (∑ i,n i) (∑ i,n i))
    (t : Fin (∑ i,n i)→(I→ZMod 2)) :
    productRoot (ZMod 2) (ZMod 2) I n (shiftedBinaryProductCochain n A t) =
      binaryStaircaseRoot n A t := by
  rw [productRoot_apply]
  simp_rw [shiftedBinaryProductCochain_rooted,Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold binaryStaircaseRoot
  rw [Fintype.sum_prod_type]
  rfl

def productSignCochain : ProductJoinCochain (ZMod 2) (ZMod 2) I n n :=
  productCochainEquiv (ZMod 2) (ZMod 2) I n n
    (PiTensorProduct.tprod (ZMod 2) (fun i=>signCupCochain (n i)))

theorem productRoot_productSignCochain :
    productRoot (ZMod 2) (ZMod 2) I n (productSignCochain n) = binaryProductReference n :=
  productRoot_reference (ZMod 2) (ZMod 2) I n (fun i=>signCupCochain (n i))

/-- Binary geometric count conditional only on support and genuine signed
product-cell cohomology of the actual shifted staircase pullbacks. -/
theorem binary_staircase_partition_count_of_product_cohomology (m : ℕ)
    (n : Fin m→ℕ) (hn : ∀i,0<n i) {D : Type*}
    (f : RealSimplex (Fin ((∑ i,n i)+1))→D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ZMod 2) (∑ i,n i) (∑ i,n i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ZMod 2) f c)
    (η : (Fin (∑ i,n i)→(Fin m→ZMod 2))→ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        n (productDeficientDegree (Fin m) n i),
      shiftedBinaryProductCochain n A t = η t • productSignCochain n +
        productTopCoboundary (ZMod 2) (ZMod 2) m n hn v) :
    (2^m)^(∑ i,n i) ≤
      2^(∑ i,n i) * Nat.multinomial Finset.univ n * Nat.factorial (2^m-1) *
        (successfulColoringPartitions (0:Fin ((∑ i,n i)+1)) (0:Fin m→ZMod 2)
          (SuccessfulColoring (Fin ((∑ i,n i)+1)) (Fin m→ZMod 2) f)).card := by
  have h := binary_staircase_partition_count_of_norm_bridge n f A hsupport η hη (by
    intro t
    obtain ⟨v,hv⟩ := hcohomology t
    refine ⟨productRoot (ZMod 2) (ZMod 2) (Fin m) n
      (productTopCoboundary (ZMod 2) (ZMod 2) m n hn v), ?_, ?_⟩
    · exact productRoot_coboundary_mem_errors (ZMod 2) (ZMod 2) m n hn v
    · rw [← productRoot_shiftedBinary,hv,map_add,map_smul,productRoot_productSignCochain])
  simpa only [Fintype.card_fin] using h

end AsymptoticSierksma
