module
public import AsymptoticSierksma.AffineDiskIntervalOrientation
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

def affineIntervalEnd {V : Type*} (a : Fin 2) (x : V) : V × Fin 2 := (x,a)

/-- The chain-homotopy orientation of the interval prism, with sign (−1)^j
when the vertical edge follows j horizontal edges. -/
def affinePrismWord {V : Type*} : List V → OrderedListChain (V × Fin 2)
  | [] => 0
  | v :: l => orderedListCone (v,0)
      (Finsupp.single ((v::l).map (affineIntervalEnd 1)) 1 - affinePrismWord l)

def affinePrismOperator (V : Type*) : OrderedListChain V →ₗ[ℤ] OrderedListChain (V × Fin 2) :=
  Finsupp.linearCombination ℤ affinePrismWord

@[simp] theorem affinePrismOperator_single {V : Type*} (l : List V) (a : ℤ) :
    affinePrismOperator V (Finsupp.single l a) = a • affinePrismWord l := by
  simp [affinePrismOperator]

theorem affinePrismOperator_cone {V : Type*} (v : V) (c : OrderedListChain V) :
    affinePrismOperator V (orderedListCone v c) = orderedListCone (v,0)
      (orderedListCone (v,1) (orderedListChainMap (affineIntervalEnd 1) c) -
        affinePrismOperator V c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,map_sub]; abel
  | single l a =>
    simp only [orderedListCone_single,affinePrismOperator_single,affinePrismWord,List.map_cons,
      smul_sub,←map_smul,orderedListChainMap_single,affineIntervalEnd,Finsupp.smul_single,
      smul_eq_mul,mul_one]

theorem affinePrismWord_boundary {V : Type*} (l : List V) :
    orderedListBoundary _ (affinePrismWord l) + affinePrismOperator V (orderedListBoundaryWord l) =
      Finsupp.single (l.map (affineIntervalEnd 1)) 1 - Finsupp.single (l.map (affineIntervalEnd 0)) 1 := by
  induction l with
  | nil => simp [affinePrismWord,orderedListBoundaryWord]
  | cons v l ih =>
    have hi := eq_sub_of_add_eq ih
    rw [affinePrismWord,orderedListBoundary_cone,orderedListBoundaryWord]
    simp only [map_sub,affinePrismOperator_cone,affinePrismOperator_single,one_smul]
    simp only [map_sub,orderedListBoundary_single,one_smul,List.map_cons,
      orderedListBoundaryWord,hi,← orderedListChainMap_boundaryWord,orderedListCone_single,
      affineIntervalEnd]
    abel

/-- The side boundary and the two end faces occur with their actual signs. -/
theorem affineInterval_prism_boundary {V : Type*} (c : OrderedListChain V) :
    orderedListBoundary _ (affinePrismOperator V c) + affinePrismOperator V (orderedListBoundary V c) =
      orderedListChainMap (affineIntervalEnd 1) c - orderedListChainMap (affineIntervalEnd 0) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,eq_sub_of_add_eq hx,eq_sub_of_add_eq hy]; abel
  | single l a =>
    simpa only [affinePrismOperator_single,map_smul,orderedListBoundary_single,
      orderedListChainMap_single,smul_add,smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one] using
      congrArg (a • ·) (affinePrismWord_boundary l)

/-- If a cochain vanishes on both ends, integration of its coboundary along
the prism equals the negative coboundary of its prism integral. -/
theorem affineInterval_relative_slant {V M : Type*} [AddCommGroup M]
    (P : OrderedListChain (V × Fin 2) →ₗ[ℤ] M) (c : OrderedListChain V)
    (h₀ : P (orderedListChainMap (affineIntervalEnd 0) c)=0)
    (h₁ : P (orderedListChainMap (affineIntervalEnd 1) c)=0) :
    P (orderedListBoundary _ (affinePrismOperator V c)) =
      -P (affinePrismOperator V (orderedListBoundary V c)) := by
  have h := congrArg P (affineInterval_prism_boundary c)
  simpa only [map_add,map_sub,h₀,h₁,sub_self,add_eq_zero_iff_eq_neg] using h


private theorem intervalPrism_zero_list {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    List.ofFn (affineIntervalPrismVertex x 0) =
      (x 0, 0) :: (List.ofFn x).map (affineIntervalEnd 1) := by
  rw [List.ofFn_succ, List.map_ofFn]
  congr 1

private theorem intervalPrism_succ_list {V : Type*} {m : ℕ} (x : Fin (m+2) → V)
    (j : Fin (m+1)) :
    List.ofFn (affineIntervalPrismVertex x j.succ) =
      (x 0,0) :: List.ofFn (affineIntervalPrismVertex (fun i => x i.succ) j) := by
  rw [List.ofFn_succ]
  congr 1
  · simp [affineIntervalPrismVertex]

/-- Explicit identification with the signed staircase simplices.
The sign convention here is the interval-first chain homotopy convention. -/
theorem affinePrismWord_eq_staircase {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    affinePrismWord (List.ofFn x) =
      ∑ j : Fin (m+1), (-1:ℤ)^j.val • Finsupp.single (List.ofFn (affineIntervalPrismVertex x j)) 1 := by
  induction m with
  | zero => simp [Fin.sum_univ_one,intervalPrism_zero_list,List.ofFn_succ,affinePrismWord,affineIntervalEnd,affineIntervalPrismVertex]
  | succ m ih =>
    rw [Fin.sum_univ_succ,intervalPrism_zero_list]
    rw [List.ofFn_succ (f:=x),affinePrismWord, ih, map_sub, map_sum]
    simp only [List.map_cons,Fin.val_zero,pow_zero,one_smul,orderedListCone_single,
      map_smul,intervalPrism_succ_list,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
      Finset.sum_neg_distrib,sub_eq_add_neg,affineIntervalEnd]

/-- Convert chain-homotopy signs to the oriented product convention. -/
theorem affinePrismWord_eq_signed_interval {V : Type*} {m : ℕ} (x : Fin (m+1) → V) :
    affinePrismWord (List.ofFn x) = (-1:ℤ)^m • affineIntervalPrismChain x := by
  rw [affinePrismWord_eq_staircase, affineIntervalPrismChain,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  have hj : j.val ≤ m := by omega
  have hs : (-1:ℤ)^m * (-1:ℤ)^(m-j.val) = (-1:ℤ)^j.val := by
    rw [←pow_add,show m+(m-j.val)=j.val+2*(m-j.val) from by omega,pow_add,pow_mul]
    norm_num
  rw [hs]

end AsymptoticSierksma
