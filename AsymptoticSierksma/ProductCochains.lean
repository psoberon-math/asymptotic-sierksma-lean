module
public import AsymptoticSierksma.TopCoboundary
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Finite face data are precisely their increasing positions and colors. -/
def orderedJoinFaceEquiv (N q : ℕ) (H : Type*) :
    OrderedJoinFace N q H ≃ (Fin (q+1) ↪o Fin (N+1)) × (Fin (q+1) → H) where
  toFun σ := (σ.positions,σ.colors)
  invFun t := ⟨t.1,t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (N q : ℕ) (H : Type*) [Fintype H] : Fintype (OrderedJoinFace N q H) :=
  Fintype.ofEquiv _ (orderedJoinFaceEquiv N q H).symm

/-- The unique representative of a face orbit whose first vertex has color zero. -/
abbrev RootedJoinFace (N q : ℕ) (H : Type*) [AddCommGroup H] :=
  {σ : OrderedJoinFace N q H // σ.colors 0 = 0}

instance (N q : ℕ) (H : Type*) [AddCommGroup H] [Fintype H] :
    Fintype (RootedJoinFace N q H) := by
  classical
  unfold RootedJoinFace
  infer_instance

/-- Normalize an actual face by translating its first color to zero. -/
def normalizeJoinFace {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) : RootedJoinFace N q H :=
  ⟨σ.translate (-σ.colors 0), by simp⟩

@[simp]
theorem normalizeJoinFace_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) : normalizeJoinFace (σ.translate t) = normalizeJoinFace σ := by
  apply Subtype.ext
  apply OrderedJoinFace.ext
  · rfl
  · funext i
    simp [normalizeJoinFace, OrderedJoinFace.translate]

@[simp]
theorem normalizeJoinFace_rooted {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : RootedJoinFace N q H) : normalizeJoinFace σ.val = σ := by
  apply Subtype.ext
  simp [normalizeJoinFace, σ.property]

/-- Orbit cochains are all functions on the canonical rooted orbit cells. -/
def cochainRootEquiv (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ) :
    OrderedJoinCochain F H N q ≃ₗ[F] (RootedJoinFace N q H → F) where
  toFun u σ := u σ.val
  invFun f := ⟨fun σ => f (normalizeJoinFace σ), by intro σ t; simp⟩
  left_inv u := by
    apply Subtype.ext
    funext σ
    exact u.property σ (-σ.colors 0)
  right_inv f := by funext σ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual product cells are tuples of ordered quotient-factor cells. -/
abbrev ProductJoinCell {I : Type*} (N q : I → ℕ) (H : Type*) :=
  ∀ i, OrderedJoinFace (N i) (q i) H

/-- All cochains on product orbit cells, represented as invariant tuple-functions. -/
def productJoinCochains (F H I : Type*) [Field F] [AddCommGroup H]
    (N q : I → ℕ) : Submodule F (ProductJoinCell N q H → F) where
  carrier := {u | ∀ σ (t : I → H), u (fun i => (σ i).translate (t i)) = u σ}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv σ t
    change u (fun i => (σ i).translate (t i))+v (fun i => (σ i).translate (t i))=u σ+v σ
    rw [hu σ t,hv σ t]
  smul_mem' := by
    intro c u hu σ t
    change c•u (fun i => (σ i).translate (t i))=c•u σ
    rw [hu σ t]

abbrev ProductJoinCochain (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :=
  ↥(productJoinCochains F H I N q)

instance (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :
    CoeFun (ProductJoinCochain F H I N q) (fun _ => ProductJoinCell N q H → F) := ⟨fun u => u.val⟩

/-- Every invariant product cochain is an arbitrary function on tuples of
rooted orbit cells; no decomposability hypothesis is imposed. -/
def productCochainRootEquiv (F H I : Type*) [Field F] [AddCommGroup H] (N q : I → ℕ) :
    ProductJoinCochain F H I N q ≃ₗ[F] ((∀ i,RootedJoinFace (N i) (q i) H) → F) where
  toFun u σ := u (fun i => (σ i).val)
  invFun f := ⟨fun σ => f (fun i=>normalizeJoinFace (σ i)), by intro σ t; simp⟩
  left_inv u := by
    apply Subtype.ext
    funext σ
    exact u.property σ (fun i=>-(σ i).colors 0)
  right_inv f := by funext σ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical delta-function basis on orbit cells. -/
def orderedJoinCochainBasis (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (N q : ℕ) : Module.Basis (RootedJoinFace N q H) F (OrderedJoinCochain F H N q) :=
  Module.Basis.ofEquivFun (cochainRootEquiv F H N q)

/-- Full finite-cell tensor comparison: the tensor product of factor
cochain spaces is equivalent to ALL invariant functions on product cells. -/
def productCochainEquiv (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
    [Fintype I] [DecidableEq I] (N q : I → ℕ) :
    (⨂[F] i, OrderedJoinCochain F H (N i) (q i)) ≃ₗ[F] ProductJoinCochain F H I N q :=
  (Basis.piTensorProduct (fun i => orderedJoinCochainBasis F H (N i) (q i))).equivFun.trans
    (productCochainRootEquiv F H I N q).symm

/-- Under the full comparison, a pure cochain tensor evaluates by the
ordinary product of its factor face values. -/
theorem productCochainEquiv_tprod (F H I : Type*) [Field F] [AddCommGroup H] [Fintype H]
    [Fintype I] [DecidableEq I] (N q : I → ℕ)
    (u : ∀ i,OrderedJoinCochain F H (N i) (q i)) (σ : ProductJoinCell N q H) :
    productCochainEquiv F H I N q (PiTensorProduct.tprod F u) σ = ∏ i,u i (σ i) := by
  simp only [productCochainEquiv, LinearEquiv.trans_apply, productCochainRootEquiv,
    LinearEquiv.coe_symm_mk, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  apply Finset.prod_congr rfl
  intro i hi
  change (orderedJoinCochainBasis F H (N i) (q i)).repr (u i) (normalizeJoinFace (σ i)) = _
  simp [orderedJoinCochainBasis, Module.Basis.ofEquivFun, cochainRootEquiv, normalizeJoinFace]
  exact (u i).property _ _

end AsymptoticSierksma
