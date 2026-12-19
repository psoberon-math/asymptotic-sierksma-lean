module
public import AsymptoticSierksma.BinaryCharacterShift
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The explicit sign transgression at the actual original top degree. -/
theorem shiftedSignFamily_top_difference {I : Type*} [Fintype I] [LinearOrder I]
    (N M : ℕ) (hN : N=M+1) (c : Fin (M+1)→I→ZMod 2)
    (t : Fin (N+1)→I→ZMod 2) :
    ∃v:OrderedJoinCochain (ZMod 2) (I→ZMod 2) N (N-1),
      topCoboundary (ZMod 2) (I→ZMod 2) N (by omega) v =
        positionShiftCochain (ZMod 2) (I→ZMod 2) N N t
          (cochainDegreeEquiv (ZMod 2) (I→ZMod 2) N hN.symm
            (coordinateSignCochain (M+1) N c)) -
          cochainDegreeEquiv (ZMod 2) (I→ZMod 2) N hN.symm
            (coordinateSignCochain (M+1) N c) := by
  subst N
  refine ⟨cochainDegreeEquiv (ZMod 2) (I→ZMod 2) (M+1) (by omega : M=M+1-1)
    (shiftedSignFamilyPrimitive (M+1) M c t),?_⟩
  simp only [topCoboundary,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [joinCoboundary_degreeEquiv,shiftedSignFamilyPrimitive_coboundary]
  apply Subtype.ext
  funext σ
  simp only [cochainDegreeEquiv_apply,map_sub,Submodule.coe_sub,Pi.sub_apply,
    cochainDegreeEquiv_refl,LinearEquiv.refl_apply]

/-- Every independent original-position shift of the full binary character
reference has the same product sign class, with the actual product differential. -/
theorem staircase_shifted_binaryCharacterReference (M k d : ℕ)
    (e : BinaryCharacterOrder M k d) (hM : 0<M)
    (t : Fin ((∑i,manuscriptDegrees 2 k d i)+1)→Fin k→ZMod 2) :
    ∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin k) (manuscriptDegrees 2 k d)
        (productDeficientDegree (Fin k) (manuscriptDegrees 2 k d) i),
      staircaseProductPullback (ZMod 2) (ZMod 2) (manuscriptDegrees 2 k d) (manuscriptDegrees 2 k d)
        (positionShiftCochain (ZMod 2) (Fin k→ZMod 2)
          (∑i,manuscriptDegrees 2 k d i) (∑i,manuscriptDegrees 2 k d i) t
          (binaryCharacterReference M k d e)) =
        productSignCochain (manuscriptDegrees 2 k d) +
          productTopCoboundary (ZMod 2) (ZMod 2) k (manuscriptDegrees 2 k d)
            (manuscriptDegrees_pos 2 k d (by omega)) v := by
  cases M with
  | zero => omega
  | succ M =>
    let n := manuscriptDegrees 2 k d
    have hN : 0<∑i,n i := by rw [binaryCharacter_total_degree (M+1) k d e];omega
    have hni : ∀i,0<n i := manuscriptDegrees_pos 2 k d (by omega)
    obtain ⟨v,hv⟩ := shiftedSignFamily_top_difference (∑i,n i) M
      (binaryCharacter_total_degree (M+1) k d e) (binaryCharacterCoefficients (M+1) k d e) t
    refine ⟨fun i=>staircaseDeficientPullback n hni (ZMod 2) i v,?_⟩
    have hs : positionShiftCochain (ZMod 2) (Fin k→ZMod 2) (∑i,n i) (∑i,n i) t
        (binaryCharacterReference (M+1) k d e) = binaryCharacterReference (M+1) k d e +
          topCoboundary (ZMod 2) (Fin k→ZMod 2) (∑i,n i) hN v := by
      exact (sub_eq_iff_eq_add.mp hv.symm).trans (add_comm _ _)
    rw [hs,map_add,staircasePullback_binaryCharacterReference,
      staircaseProductPullback_eq_cochainPullback,staircaseCochainPullback_topCoboundary]

/-- The full family of shifted cohomology conditions follows from a single
original cochain cohomologous to the actual binary character product. -/
theorem staircase_shifted_cohomologous_binary_reference (M k d : ℕ)
    (e : BinaryCharacterOrder M k d) (hM : 0<M)
    (A : OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2)
      (∑i,manuscriptDegrees 2 k d i) (∑i,manuscriptDegrees 2 k d i))
    (b : OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2)
      (∑i,manuscriptDegrees 2 k d i) ((∑i,manuscriptDegrees 2 k d i)-1))
    (hA : A=binaryCharacterReference M k d e +
      topCoboundary (ZMod 2) (Fin k→ZMod 2) (∑i,manuscriptDegrees 2 k d i)
        (by rw [binaryCharacter_total_degree M k d e];exact hM) b)
    (t : Fin (∑i,manuscriptDegrees 2 k d i)→Fin k→ZMod 2) :
    ∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin k) (manuscriptDegrees 2 k d)
        (productDeficientDegree (Fin k) (manuscriptDegrees 2 k d) i),
      shiftedBinaryProductCochain (manuscriptDegrees 2 k d) A t =
        productSignCochain (manuscriptDegrees 2 k d) +
          productTopCoboundary (ZMod 2) (ZMod 2) k (manuscriptDegrees 2 k d)
            (manuscriptDegrees_pos 2 k d (by omega)) v := by
  let n := manuscriptDegrees 2 k d
  have hN : 0<∑i,n i := by rw [binaryCharacter_total_degree M k d e];exact hM
  have hni : ∀i,0<n i := manuscriptDegrees_pos 2 k d (by omega)
  let s : Fin ((∑i,n i)+1)→Fin k→ZMod 2 := Fin.cons 0 t
  obtain ⟨v,hv⟩ := staircase_shifted_binaryCharacterReference M k d e hM s
  let w := positionShiftCochain (ZMod 2) (Fin k→ZMod 2) (∑i,n i) ((∑i,n i)-1) s b
  refine ⟨v+(fun i=>staircaseDeficientPullback n hni (ZMod 2) i w),?_⟩
  unfold shiftedBinaryProductCochain
  rw [hA,map_add,map_add,hv,positionShiftCochain_topCoboundary,
    staircaseProductPullback_eq_cochainPullback,
    staircaseCochainPullback_topCoboundary (ZMod 2) (ZMod 2) k n hni hN w,map_add]
  abel

/-- Only an original supported cochain in the actual binary character class
remains as input; every staircase, shift, root and partition count is proved. -/
theorem binary_staircase_count_from_character_reference (M k d : ℕ)
    (e : BinaryCharacterOrder M k d) (hM : 0<M) {D : Type*}
    (f : RealSimplex (Fin ((∑i,manuscriptDegrees 2 k d i)+1))→D)
    (A : OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2)
      (∑i,manuscriptDegrees 2 k d i) (∑i,manuscriptDegrees 2 k d i))
    (hsupport : ∀colors,A (OrderedJoinFace.top colors)≠0→
      SuccessfulColoring (Fin ((∑i,manuscriptDegrees 2 k d i)+1)) (Fin k→ZMod 2) f colors)
    (b : OrderedJoinCochain (ZMod 2) (Fin k→ZMod 2)
      (∑i,manuscriptDegrees 2 k d i) ((∑i,manuscriptDegrees 2 k d i)-1))
    (hA : A=binaryCharacterReference M k d e +
      topCoboundary (ZMod 2) (Fin k→ZMod 2) (∑i,manuscriptDegrees 2 k d i)
        (by rw [binaryCharacter_total_degree M k d e];exact hM) b) :
    (2^k)^(∑i,manuscriptDegrees 2 k d i) ≤
      2^(∑i,manuscriptDegrees 2 k d i) * Nat.multinomial Finset.univ (manuscriptDegrees 2 k d) *
        Nat.factorial (2^k-1) *
          (successfulColoringPartitions (0:Fin ((∑i,manuscriptDegrees 2 k d i)+1))
            (0:Fin k→ZMod 2)
            (SuccessfulColoring (Fin ((∑i,manuscriptDegrees 2 k d i)+1)) (Fin k→ZMod 2) f)).card := by
  exact binary_staircase_partition_count_of_product_cohomology k (manuscriptDegrees 2 k d)
    (manuscriptDegrees_pos 2 k d (by omega)) f A hsupport (fun _=>1) (fun _=>one_ne_zero)
    (fun t=>by simpa only [one_smul] using
      staircase_shifted_cohomologous_binary_reference M k d e hM A b hA t)

end AsymptoticSierksma
