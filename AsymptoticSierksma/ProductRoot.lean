module
public import AsymptoticSierksma.ProductCochains
public import AsymptoticSierksma.PartialNorm
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- Rooting an arbitrary product-cell cochain is the explicit sum over
all rooted factor words in the genuine tensor product of factor spaces. -/
def productRoot : ProductJoinCochain F H I n n →ₗ[F]
    (⨂[F] i, ColorTensor F (Fin (n i)) H) where
  toFun u := ∑ w : ∀ i, Fin (n i) → H,
    u (fun i => OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
      PiTensorProduct.tprod F (fun i => wordTensor F (Fin (n i)) H (w i))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem productRoot_apply (u : ProductJoinCochain F H I n n) :
    productRoot F H I n u = ∑ w : ∀ i, Fin (n i) → H,
      u (fun i => OrderedJoinFace.top (Fin.cons (0:H) (w i))) •
        PiTensorProduct.tprod F (fun i => wordTensor F (Fin (n i)) H (w i)) := rfl

/-- The explicit rooting agrees with the tensor product of the certified
factor root maps on every cochain, by the full finite-cell comparison. -/
theorem productRoot_comp_equiv :
    (productRoot F H I n).comp (productCochainEquiv F H I n n).toLinearMap =
      PiTensorProduct.map (fun i => rootedTensor F H (n i)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro u
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, productRoot_apply, productCochainEquiv_tprod,
    PiTensorProduct.map_tprod, rootedTensor_apply]
  rw [(PiTensorProduct.tprod F).map_sum]
  simp only [MultilinearMap.map_smul_univ]

section Range
variable {F I} {A M : I → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module F (A i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module F (M i)]

omit [Fintype I] in
/-- A pointwise image condition in one factor puts the full tensor map
inside the corresponding partial image, for arbitrary tensors. -/
theorem tensorMap_range_le_partial (L : ∀ i, A i →ₗ[F] M i) (i : I) (T : M i →ₗ[F] M i)
    (h : ∀a,L i a ∈ LinearMap.range T) :
    LinearMap.range (PiTensorProduct.map L) ≤ LinearMap.range (tensorPartialMap i T) := by
  rintro z ⟨x,rfl⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c a =>
    obtain ⟨y,hy⟩ := h (a i)
    rw [map_smul]
    apply Submodule.smul_mem
    refine ⟨PiTensorProduct.tprod F (Function.update (fun j=>L j (a j)) i y), ?_⟩
    simp only [tensorPartialMap, PiTensorProduct.map_tprod]
    congr 1
    funext j
    by_cases hj : j=i
    · subst j; simpa using hy
    · simp [Function.update_of_ne hj]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end Range

/-- A codimension-one product cell is deficient in exactly one factor. -/
def productDeficientDegree (i : I) : I → ℕ := Function.update n i (n i-1)

/-- The actual factor differential, with identity maps in every other
factor. Degree equalities perform only transparent index transports. -/
def productFactorCoboundary (hn : ∀i,0<n i) (i j : I) :
    OrderedJoinCochain F H (n j) (productDeficientDegree I n i j) →ₗ[F]
      OrderedJoinCochain F H (n j) (n j) :=
  if h : j=i then
    (topCoboundary F H (n j) (hn j)).comp
      (cochainDegreeEquiv F H (n j) (by simp [productDeficientDegree,h])).toLinearMap
  else
    (cochainDegreeEquiv F H (n j) (by simp [productDeficientDegree,Function.update_of_ne h])).toLinearMap

/-- One unsigned component of the product-cell differential, on ALL
invariant tuple-function cochains via the certified finite-cell equivalence. -/
def productCoboundaryAt (hn : ∀i,0<n i) (i : I) :
    ProductJoinCochain F H I n (productDeficientDegree I n i) →ₗ[F]
      ProductJoinCochain F H I n n :=
  (productCochainEquiv F H I n n).toLinearMap.comp
    ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)).comp
      (productCochainEquiv F H I n (productDeficientDegree I n i)).symm.toLinearMap)

/-- The precise sum of partial norm images, with no invariance requirement
on any other factor of an error tensor. -/
def productRootErrors : Submodule F (⨂[F] i,ColorTensor F (Fin (n i)) H) :=
  ⨆ i, LinearMap.range (tensorPartialMap i (∑ t:H,colorTensorTranslation F H (Fin (n i)) t))

/-- Rooting the differential in one actual product factor lands in that
factor's genuine partial-norm image, even for arbitrary product cochains. -/
theorem productRoot_coboundaryAt_mem (hn : ∀i,0<n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) :
    productRoot F H I n (productCoboundaryAt F H I n hn i v) ∈
      LinearMap.range (tensorPartialMap i (∑ t:H,colorTensorTranslation F H (Fin (n i)) t)) := by
  let L := fun j => (rootedTensor F H (n j)).comp (productFactorCoboundary F H I n hn i j)
  have hi : ∀ a,L i a ∈ LinearMap.range (∑ t:H,colorTensorTranslation F H (Fin (n i)) t) := by
    intro a
    obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm F H (n i) (hn i)
      (cochainDegreeEquiv F H (n i) (by simp [productDeficientDegree]) a)
    exact ⟨z,by simpa [L,productFactorCoboundary,LinearMap.comp_apply,LinearMap.sum_apply] using hz.symm⟩
  have hm := tensorMap_range_le_partial L i _ hi
  let x := (productCochainEquiv F H I n (productDeficientDegree I n i)).symm v
  have he : productRoot F H I n (productCoboundaryAt F H I n hn i v) =
      (PiTensorProduct.map L) x := by
    change (productRoot F H I n)
      ((productCochainEquiv F H I n n) ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)) x)) = _
    have hc := LinearMap.congr_fun (productRoot_comp_equiv F H I n)
      ((PiTensorProduct.map (productFactorCoboundary F H I n hn i)) x)
    refine hc.trans ?_
    exact LinearMap.congr_fun (PiTensorProduct.map_comp (fun j=>rootedTensor F H (n j))
      (productFactorCoboundary F H I n hn i)).symm x
  rw [he]
  exact hm ⟨x,rfl⟩

/-- A single actual factor coboundary gives an allowed product-root error. -/
theorem productRoot_coboundaryAt_mem_errors (hn : ∀i,0<n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) :
    productRoot F H I n (productCoboundaryAt F H I n hn i v) ∈ productRootErrors F H I n :=
  (le_iSup (fun j => LinearMap.range (tensorPartialMap j
    (∑ t:H,colorTensorTranslation F H (Fin (n j)) t))) i)
    (productRoot_coboundaryAt_mem F H I n hn i v)

/-- The usual product orientation sign preceding the deficient factor. -/
def productKoszulSign (F : Type*) [Field F] (k : ℕ) (n : Fin k → ℕ) (i : Fin k) : F :=
  (-1 : F)^(∑ j : Fin k, if j < i then n j else 0)

/-- The genuine signed codimension-one differential for product cells.
Its domain includes arbitrary invariant cochains in every deficient position. -/
def productTopCoboundary (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0<n i) :
    (∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i)) →ₗ[F]
      ProductJoinCochain F H (Fin k) n n where
  toFun v := ∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)
  map_add' _ _ := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i hi
    exact smul_comm _ _ _

/-- Rooting any genuine signed product coboundary lands in the precise
sum of partial norm images, without additional invariance assumptions. -/
theorem productRoot_coboundary_mem_errors (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0<n i)
    (v : ∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i)) :
    productRoot F H (Fin k) n (productTopCoboundary F H k n hn v) ∈
      productRootErrors F H (Fin k) n := by
  change productRoot F H (Fin k) n
    (∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (productRoot_coboundaryAt_mem_errors F H (Fin k) n hn i (v i))

/-- Product reference cochains root to the tensor product of their actual roots. -/
theorem productRoot_reference (u : ∀i,OrderedJoinCochain F H (n i) (n i)) :
    productRoot F H I n (productCochainEquiv F H I n n (PiTensorProduct.tprod F u)) =
      PiTensorProduct.tprod F (fun i=>rootedTensor F H (n i) (u i)) := by
  have h := LinearMap.congr_fun (productRoot_comp_equiv F H I n) (PiTensorProduct.tprod F u)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,PiTensorProduct.map_tprod] using h

end AsymptoticSierksma
