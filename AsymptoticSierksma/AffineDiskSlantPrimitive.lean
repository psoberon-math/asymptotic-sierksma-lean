module
public import AsymptoticSierksma.AffineDiskCubeSlant
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

abbrev homogeneousListChains (V : Type*) (m : ℕ) :=
  Finsupp.supported ℤ ℤ {l : List V | l.length=m+1}

theorem affinePrismOperator_homogeneous {V : Type*} {m : ℕ} {c : OrderedListChain V}
    (hc : c∈homogeneousListChains V m) :
    affinePrismOperator V c ∈ homogeneousListChains (V × Fin 2) (m+1) := by
  apply orderedListMap_mem_of_supported _ _ _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  rw [affinePrismOperator_single,one_smul,affinePrismWord_eq_staircase]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Finsupp.single_mem_supported ℤ _ (List.length_ofFn)

theorem affineCubePrism_homogeneous {V : Type*} {m : ℕ} (q : ℕ) {c : OrderedListChain V}
    (hc : c ∈ homogeneousListChains V m) :
    affineCubePrism q c ∈ homogeneousListChains (affineCubeSlots V q) (m+q) := by
  induction q with
  | zero => exact hc
  | succ q ih => exact affinePrismOperator_homogeneous ih

theorem affinePrism_integrate_suspension {V F : Type*} [Field F] (m : ℕ)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))
      (affinePrismOperator V c) =
        (-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u) c := by
  apply listChainMaps_eq_of_supported
    ((evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))).comp (affinePrismOperator V))
    ((-1:ℤ)^m • evalListCochain (tupleListCochain (m+1) u)) _ c hc
  intro l hl
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,affinePrismOperator_single,one_smul,
    affinePrismWord_eq_signed_interval,map_smul,affineIntervalPrismChain_suspension,
    evalListCochain_single,tupleListCochain_ofFn]

def affineCubeSuspension {V F : Type*} [Field F] {m : ℕ} (u : TupleCochain F V m) :
    (q : ℕ) → TupleCochain F (affineCubeSlots V q) (m+q)
  | 0 => u
  | q+1 => affineIntervalSuspension (affineCubeSuspension u q)

def affineCubeOrientationSign (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | q+1 => (-1:ℤ)^(m+q) * affineCubeOrientationSign m q

theorem affineCubeOrientationSign_sq (m q : ℕ) : (affineCubeOrientationSign m q)^2=1 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [affineCubeOrientationSign,mul_pow,ih,←pow_mul,Nat.mul_comm,pow_mul]; norm_num

/-- Pairing with the relative cubical orientation is multiplication by a
proved unit, on every chain in the indicated degree. -/
theorem affineCube_integrate_suspension {V F : Type*} [Field F] (m q : ℕ)
    (u : TupleCochain F V m) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m) :
    evalListCochain (tupleListCochain (m+q+1) (affineCubeSuspension u q)) (affineCubePrism q c) =
      affineCubeOrientationSign m q • evalListCochain (tupleListCochain (m+1) u) c := by
  induction q with
  | zero => simp [affineCubePrism,affineCubeSuspension,affineCubeOrientationSign]
  | succ q ih =>
    change evalListCochain (tupleListCochain _ (affineIntervalSuspension (affineCubeSuspension u q)))
      (affinePrismOperator _ (affineCubePrism q c)) = _
    rw [affinePrism_integrate_suspension _ _ _ (affineCubePrism_homogeneous q hc),ih,
      affineCubeOrientationSign,mul_smul]

/-- Integrating an actual relative primitive on the product yields a primitive
on the base, with the cubical unit and the boundary sign made explicit. -/
theorem affineCube_descend_relative_primitive {V F : Type*} [Field F] (m q : ℕ)
    (u : TupleCochain F V m) (P : OrderedListChain (affineCubeSlots V q) →ₗ[ℤ] F)
    (hside : AffineCubeRelative q P) (c : OrderedListChain V) (hc : c∈homogeneousListChains V m)
    (hexact : evalListCochain (tupleListCochain (m+q+1) (affineCubeSuspension u q))
      (affineCubePrism q c) = P (orderedListBoundary _ (affineCubePrism q c))) :
    evalListCochain (tupleListCochain (m+1) u) c =
      (affineCubeOrientationSign m q * (-1:ℤ)^q) • P (affineCubePrism q (orderedListBoundary V c)) := by
  rw [affineCube_integrate_suspension _ _ _ _ hc, affineCube_relative_slant q P hside] at hexact
  rw [mul_smul,←hexact,←mul_smul,←sq,affineCubeOrientationSign_sq,one_smul]
end AsymptoticSierksma
