module
public import AsymptoticSierksma.RelativeCarrierDescent
public import AsymptoticSierksma.IteratedCellChains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The same actual side tracked through every centroid subdivision. -/
def iteratedSideCarrier (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex) :
    (r : ℕ)→Set (K.iterate r).geometry.Vertex
  | 0 => B
  | r+1 => barycentricSideCarrier (K.iterate r).geometry.complex (iteratedSideCarrier K B r)

/-- Actual iterated signed subdivision preserves every original side. -/
theorem iteratedCellBarycentricChainMap_side_supported
    (K : EquivariantGeometricComplex G E) (fallback : BarycentricVertex K.geometry.complex)
    (B : Set K.geometry.Vertex) (r n : ℕ) (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    iteratedCellBarycentricChainMap K fallback n r z∈
      orderedListSupported (K.iterate r).geometry.Vertex n (iteratedSideCarrier K B r) := by
  induction r with
  | zero => exact hzB
  | succ r ih =>
    exact cellBarycentricChainMap_side_supported (K.iterate r).geometry.complex
      (iteratedCellFallback K fallback r) (iteratedSideCarrier K B r) n _
      (iteratedCellBarycentricChainMap_supported K fallback n r z hzK) ih

/-- Compose actual face-carrier vertex selectors back to the original vertices. -/
def iteratedCarrierSelector (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex) :
    (r : ℕ)→(K.iterate r).geometry.Vertex→K.geometry.Vertex
  | 0 => id
  | r+1 => fun v=>iteratedCarrierSelector K L r (L r v)

theorem iteratedCarrierSelector_side (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex) (r : ℕ)
    (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    iteratedCarrierSelector K L r v∈B := by
  induction r with
  | zero => exact hv
  | succ r ih => exact ih (L r v) (hv (L r v) (hL r v))

/-- The composite selector remains equivariant when each actual selector is. -/
theorem iteratedCarrierSelector_equivariant (K : EquivariantGeometricComplex G E)
    (L : (r : ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s) (r : ℕ) (g:G)
    (v : (K.iterate r).geometry.Vertex) :
    iteratedCarrierSelector K L r (g • v)=g • iteratedCarrierSelector K L r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact (congrArg (iteratedCarrierSelector K L r) (hL r g v)).trans (ih (L r v))

/-- Freeness supplies the carrier-preserving equivariant selectors at every
actual refinement stage, so their existence is not an extra geometric premise. -/
theorem exists_iteratedCarrierSelectors (K : EquivariantGeometricComplex G E)
    (hfree : ∀(g:G)(s:Finset K.geometry.Vertex),s∈K.geometry.complex →g • s=s →g=1) :
    ∃L : (r:ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex,
      (∀r s,L r s∈s.val) ∧
      ∀r (g:G) s,L r ((K.iterate (r+1)).vertexAction.smul g s)=g • L r s := by
  choose L hLm hLe using fun r=>K.iterate_face_selector hfree r
  exact ⟨L,hLm,hLe⟩

/-- The whole actual subdivision/selector composite preserves each side,
even though the homotopy correcting it may use repeated vertices. -/
theorem iteratedLastVertex_side_supported
    (K : EquivariantGeometricComplex G E) (fallback : BarycentricVertex K.geometry.complex)
    (L : (r : ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex) (r n : ℕ)
    (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    orderedListChainMap (iteratedCarrierSelector K L r)
      (iteratedCellBarycentricChainMap K fallback n r z)∈orderedListSupported K.geometry.Vertex n B := by
  apply orderedListMap_mem_of_supported (orderedListChainMap (iteratedCarrierSelector K L r))
    {w : List (K.iterate r).geometry.Vertex | w.length=n ∧ ∀s∈w,s∈iteratedSideCarrier K B r} _ _
    (iteratedCellBarycentricChainMap_side_supported K fallback B r n z hzK hzB)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  exact iteratedCarrierSelector_side K L hL B r s (hw.2 s hs)

/-- Actual signed descent through any number of centroid subdivisions retains
zero on every original side separately. -/
theorem iteratedCellDescendedPrimitive_zero_on_side {M : Type*}
    [AddCommGroup M] [Module ℤ M]
    (K : EquivariantGeometricComplex G E) [Inhabited K.geometry.Vertex]
    (fallback : BarycentricVertex K.geometry.complex)
    (L : (r : ℕ)→BarycentricVertex (K.iterate r).geometry.complex→(K.iterate r).geometry.Vertex)
    (hL : ∀r s,L r s∈s.val) (B : Set K.geometry.Vertex)
    (r n : ℕ) (u : OrderedListChain K.geometry.Vertex→ₗ[ℤ]M)
    (ψ : OrderedListChain (K.iterate r).geometry.Vertex→ₗ[ℤ]M)
    (hu : ∀z,z∈orderedListSupported K.geometry.Vertex (n+1) B →u z=0)
    (hψ : ∀z,z∈orderedListSupported (K.iterate r).geometry.Vertex n
      (iteratedSideCarrier K B r) →ψ z=0)
    (z : OrderedListChain K.geometry.Vertex)
    (hzK : z∈orderedComplexChains K.geometry.complex n)
    (hzB : z∈orderedListSupported K.geometry.Vertex n B) :
    carrierDescendedPrimitive
      (fun q=>(orderedListChainMap (iteratedCarrierSelector K L r)).comp
        (iteratedCellBarycentricChainMap K fallback q r))
      firstListAnchor (fun q=>iteratedCellBarycentricChainMap K fallback q r) u ψ n z=0 := by
  exact carrierDescendedPrimitive_zero_on_side K.geometry.complex
    (fun q=>(orderedListChainMap (iteratedCarrierSelector K L r)).comp
      (iteratedCellBarycentricChainMap K fallback q r))
    firstListAnchor firstListAnchor_mem (fun q=>iteratedCellBarycentricChainMap K fallback q r)
    B (iteratedSideCarrier K B r)
    (fun q w hwK hwB=>iteratedLastVertex_side_supported K fallback L hL B r q w hwK hwB)
    (fun q w hwK hwB=>iteratedCellBarycentricChainMap_side_supported K fallback B r q w hwK hwB)
    u ψ n hu hψ z hzK hzB

end AsymptoticSierksma
