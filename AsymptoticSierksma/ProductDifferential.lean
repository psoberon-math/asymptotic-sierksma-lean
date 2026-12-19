module
public import AsymptoticSierksma.ProductRoot
public import AsymptoticSierksma.GradedCochains
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Delete one vertex of an actual positive-dimensional top face. -/
def deleteTopFace {H : Type*} {b : ℕ} (hb : 0<b)
    (σ : OrderedJoinFace b b H) (j : Fin (b+1)) : OrderedJoinFace b (b-1) H :=
  (σ.castDegree (by omega : b=(b-1)+1)).delete (j.cast (by omega : b+1=(b-1)+2))

/-- The top differential is exactly the usual oriented face-deletion sum. -/
theorem topCoboundary_apply (F H : Type*) [Field F] [AddCommGroup H]
    (b : ℕ) (hb : 0<b) (v : OrderedJoinCochain F H b (b-1)) (σ : OrderedJoinFace b b H) :
    topCoboundary F H b hb v σ =
      ∑ j : Fin (b+1), (-1:F)^j.val * v (deleteTopFace hb σ j) := by
  cases b with
  | zero => omega
  | succ b => rfl

variable (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
  [Fintype I] [DecidableEq I] (n : I → ℕ)

/-- The actual codimension-one tuple obtained by deleting one vertex in
exactly one factor; all other factor faces remain unchanged. -/
def productDeleteTopCell (hn : ∀i,0<n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) : ProductJoinCell n (productDeficientDegree I n i) H := by
  intro l
  by_cases h : l=i
  · subst l
    exact (deleteTopFace (hn i) (σ i) j).castDegree (by simp [productDeficientDegree])
  · exact (σ l).castDegree (by simp [productDeficientDegree,Function.update_of_ne h])

omit [AddCommGroup H] [Fintype H] [Fintype I] in
@[simp]
theorem productDeleteTopCell_self (hn : ∀i,0<n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) :
    productDeleteTopCell H I n hn σ i j i =
      (deleteTopFace (hn i) (σ i) j).castDegree (by simp [productDeficientDegree]) := by
  simp [productDeleteTopCell]

omit [AddCommGroup H] [Fintype H] [Fintype I] in
@[simp]
theorem productDeleteTopCell_ne (hn : ∀i,0<n i) (σ : ProductJoinCell n n H) (i : I)
    (j : Fin (n i+1)) (l : I) (hl : l≠i) :
    productDeleteTopCell H I n hn σ i j l =
      (σ l).castDegree (by simp [productDeficientDegree,Function.update_of_ne hl]) := by
  simp [productDeleteTopCell,hl]

/-- Evaluation at one actual tuple cell. -/
def productCochainEval {q : I → ℕ} (σ : ProductJoinCell n q H) :
    ProductJoinCochain F H I n q →ₗ[F] F where
  toFun v := v σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Factor expansion at one coordinate, used for the product differential. -/
theorem prod_eq_sum_prod_of_one_coordinate {J : Type*} [Fintype J]
    (i : I) (g : I → F) (c : J → F) (h : J → I → F)
    (hi : g i = ∑j,c j*h j i) (hother : ∀j l,l≠i → h j l=g l) :
    (∏l,g l) = ∑j,c j*∏l,h j l := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),hi,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_prod_erase Finset.univ (h j) (Finset.mem_univ i)]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro l hl
  exact (hother j l (Finset.ne_of_mem_erase hl)).symm

/-- The unsigned factor differential has the genuine alternating deletion
formula first on pure factor cochains. -/
theorem productCoboundaryAt_tprod_apply (hn : ∀i,0<n i) (i : I)
    (u : ∀l,OrderedJoinCochain F H (n l) (productDeficientDegree I n i l))
    (σ : ProductJoinCell n n H) :
    productCoboundaryAt F H I n hn i
      (productCochainEquiv F H I n (productDeficientDegree I n i) (PiTensorProduct.tprod F u)) σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val *
        ∏l,u l (productDeleteTopCell H I n hn σ i j l) := by
  simp only [productCoboundaryAt,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply,PiTensorProduct.map_tprod,productCochainEquiv_tprod]
  apply prod_eq_sum_prod_of_one_coordinate F I i
  · simp [productFactorCoboundary,topCoboundary_apply,cochainDegreeEquiv_apply,
      productDeleteTopCell]
  · intro j l hl
    simp [productFactorCoboundary,productDeleteTopCell,hl,cochainDegreeEquiv_apply]

/-- The actual factor differential on arbitrary product-cell cochains is
exactly the signed deletion sum in the deficient factor. -/
theorem productCoboundaryAt_apply (hn : ∀i,0<n i) (i : I)
    (v : ProductJoinCochain F H I n (productDeficientDegree I n i)) (σ : ProductJoinCell n n H) :
    productCoboundaryAt F H I n hn i v σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val * v (productDeleteTopCell H I n hn σ i j) := by
  let e := productCochainEquiv F H I n (productDeficientDegree I n i)
  let L := (productCochainEval F H I n σ).comp (productCoboundaryAt F H I n hn i)
  let R : ProductJoinCochain F H I n (productDeficientDegree I n i) →ₗ[F] F :=
    ∑ j : Fin (n i+1), (-1:F)^j.val • productCochainEval F H I n (productDeleteTopCell H I n hn σ i j)
  have he : L.comp e.toLinearMap = R.comp e.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro u
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,L,R]
    change productCoboundaryAt F H I n hn i (e (PiTensorProduct.tprod F u)) σ =
      ∑ j : Fin (n i+1), (-1:F)^j.val * e (PiTensorProduct.tprod F u)
        (productDeleteTopCell H I n hn σ i j)
    simp only [e,productCochainEquiv_tprod,productCoboundaryAt_tprod_apply]
  have h := LinearMap.congr_fun he (e.symm v)
  simpa [L,R,productCochainEval] using h

/-- The complete signed product differential, evaluated on an actual
product cell, including both Koszul and vertex-deletion signs. -/
theorem productTopCoboundary_apply (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (k : ℕ) (n : Fin k → ℕ) (hn : ∀i,0<n i)
    (v : ∀i,ProductJoinCochain F H (Fin k) n (productDeficientDegree (Fin k) n i))
    (σ : ProductJoinCell n n H) :
    productTopCoboundary F H k n hn v σ =
      ∑ i : Fin k, ∑ j : Fin (n i+1),
        (-1:F)^((∑ l : Fin k, if l < i then n l else 0)+j.val) *
          v i (productDeleteTopCell H (Fin k) n hn σ i j) := by
  change (∑ i, productKoszulSign F k n i • productCoboundaryAt F H (Fin k) n hn i (v i)) σ = _
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [productCoboundaryAt_apply,Finset.mul_sum,productKoszulSign,pow_add,mul_assoc]

end AsymptoticSierksma
