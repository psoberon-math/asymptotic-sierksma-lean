module
public import AsymptoticSierksma.EquivariantCellChains

/-!
# Actual iterated signed cell subdivision

These maps use the genuine vertex types of each equivariant barycentric
refinement. They preserve augmentation, commute with signed boundary,
remain equivariant on valid cells, and are supported on actual refined cells.
-/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- A harmless fallback in each actual refinement; each later one is a singleton face. -/
def iteratedCellFallback (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) :
    (r : ℕ) → BarycentricVertex (K.iterate r).geometry.complex
  | 0 => fallback
  | r+1 => by
    classical
    exact ⟨{iteratedCellFallback K fallback r},
      (barycentricSubdivision (K.iterate r).geometry.complex).singleton_mem _⟩

/-- Composition of the actual signed subdivision maps along the genuine
iterated complexes, with no replacement of their vertex sets. -/
def iteratedCellBarycentricChainMap (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n : ℕ) :
    (r : ℕ) → OrderedListChain K.geometry.Vertex →ₗ[ℤ]
      OrderedListChain (K.iterate r).geometry.Vertex
  | 0 => LinearMap.id
  | r+1 => (cellBarycentricChainMap (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) n).comp (iteratedCellBarycentricChainMap K fallback n r)

/-- Every genuine refined subdivision chain is supported on actual refined cells. -/
theorem iteratedCellBarycentricChainMap_supported (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n) :
    iteratedCellBarycentricChainMap K fallback n r z∈
      orderedComplexChains (K.iterate r).geometry.complex n := by
  induction r with
  | zero => exact hz
  | succ r ih =>
    exact cellBarycentricChainMap_supported (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) n _ ih

/-- Signed boundary commutes with every actual iterate. -/
theorem iteratedCellBarycentricChainMap_boundary (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) :
    orderedListBoundary (K.iterate r).geometry.Vertex
      (iteratedCellBarycentricChainMap K fallback (n+1) r z) =
    iteratedCellBarycentricChainMap K fallback n r (orderedListBoundary K.geometry.Vertex z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change orderedListBoundary (BarycentricVertex (K.iterate r).geometry.complex)
      (cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
        (n+1) (iteratedCellBarycentricChainMap K fallback (n+1) r z)) = _
    rw [cellBarycentricChainMap_boundary,ih]
    rfl

/-- Every actual iterate is equivariant on valid source chains. -/
theorem iteratedCellBarycentricChainMap_equivariant (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n)
    (g : G) :
    orderedListChainMap (fun x : (K.iterate r).geometry.Vertex => g • x)
      (iteratedCellBarycentricChainMap K fallback n r z) =
    iteratedCellBarycentricChainMap K fallback n r
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x) z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change orderedListChainMap (fun x : (K.iterate r).subdivide.geometry.Vertex => g • x)
      (cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
        n (iteratedCellBarycentricChainMap K fallback n r z)) = _
    rw [cellBarycentricChainMap_equivariant (K.iterate r) _ n _
      (iteratedCellBarycentricChainMap_supported K fallback n r z hz) g,ih]
    rfl

/-- The augmented empty generator is preserved by one subdivision. -/
theorem cellBarycentricChainMap_empty {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K) (a : ℤ) :
    cellBarycentricChainMap K fallback 0 (Finsupp.single [] a)=Finsupp.single [] a := by
  classical
  simp [cellBarycentricChainMap,barycentricChainWord]

/-- The actual iterated map preserves augmentation. -/
theorem iteratedCellBarycentricChainMap_empty (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (r : ℕ) (a : ℤ) :
    iteratedCellBarycentricChainMap K fallback 0 r (Finsupp.single [] a)=Finsupp.single [] a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K fallback r)
      0 (iteratedCellBarycentricChainMap K fallback 0 r (Finsupp.single [] a)) = _
    rw [ih,cellBarycentricChainMap_empty]
    rfl

/-- The genuine iterated subdivision has no dependence on fallback choices
when applied to valid source chains. -/
theorem iteratedCellBarycentricChainMap_fallback_independent (K : EquivariantGeometricComplex G E)
    (f₁ f₂ : BarycentricVertex K.geometry.complex) (n r : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n) :
    iteratedCellBarycentricChainMap K f₁ n r z=iteratedCellBarycentricChainMap K f₂ n r z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K f₁ r)
      n (iteratedCellBarycentricChainMap K f₁ n r z) =
      cellBarycentricChainMap (K.iterate r).geometry.complex (iteratedCellFallback K f₂ r)
      n (iteratedCellBarycentricChainMap K f₂ n r z)
    rw [ih]
    exact cellBarycentricChainMap_fallback_independent (K.iterate r).geometry.complex _ _ n _
      (iteratedCellBarycentricChainMap_supported K f₂ n r z hz)

end AsymptoticSierksma
