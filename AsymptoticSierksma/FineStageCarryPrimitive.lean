module
public import AsymptoticSierksma.TargetCellCarry

/-!
# The explicit primitive on a sufficiently fine subdivision

A genuine simplicial selector into the finite target makes its target carry
cochain vanish on the actual signed subdivision. The checked least-lift
naturality correction therefore supplies the required primitive there.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Evaluation of a pulled-back list cochain is evaluation after the actual
linear map on integral chains. -/
theorem evalListCochain_vertexMap {V W M : Type*} [AddCommGroup M]
    (φ : List W → M) (a : V → W) (z : OrderedListChain V) :
    evalListCochain φ (orderedListChainMap a z) =
      evalListCochain (fun l => φ (l.map a)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l c => simp

/-- The carry cochain itself pulls back along vertex maps without any
injectivity or ordering assumption. -/
theorem evalListCarry_vertexMap {V W : Type*} (p k : ℕ)
    (label : W → ZMod p) (a : V → W) (z : OrderedListChain V) :
    evalListCochain (listCarryCochain p k label) (orderedListChainMap a z) =
      evalListCochain (listCarryCochain p k (fun v => label (a v))) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listCarryCochain_map p k (fun v => label (a v)) label a 0
    (fun v => (add_zero _).symm) l

/-- The explicit correction evaluated on the boundary of the genuine
subdivision equals the original carry evaluated after its chosen vertex map.
The dimension hypothesis is the exact finite target dimension. -/
theorem fineStage_carry_primitive {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [Fact p.Prime] (hdim : 2*(k+1)=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (targetLabel : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (sourceLabel : V → ZMod p) (L : BarycentricVertex K → V)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*(k+1)+1)) :
    evalListCochain (listCarryCochain p (k+1) sourceLabel)
      (orderedListChainMap L (cellBarycentricChainMap K fallback (2*(k+1)+1) z)) =
    evalListCochain (listCarryPrimitive p k
      (fun s => targetLabel (selectorFaceImage K a ha s)) (fun s => sourceLabel (L s)))
      (orderedListBoundary (BarycentricVertex K)
        (cellBarycentricChainMap K fallback (2*(k+1)+1) z)) := by
  classical
  letI : Fintype (BarycentricVertex K) := Fintype.ofFinite _
  rw [evalListCarry_vertexMap]
  have hsupport := cellBarycentricChainMap_supported K fallback (2*(k+1)+1) z hz
  have hhom : cellBarycentricChainMap K fallback (2*(k+1)+1) z ∈
      Finsupp.supported ℤ ℤ {l | l.length=2*k+3} := by
    apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hsupport
    intro l hl
    have hh := hl.1
    change l.length=2*k+3
    change l.length=2*(k+1)+1 at hh
    omega
  have h := listCarryPrimitive_chain_coboundary p k
    (fun s => targetLabel (selectorFaceImage K a ha s)) (fun s => sourceLabel (L s)) _ hhom
  rw [targetCarry_cellBarycentricChainMap_zero p (k+1) hdim K fallback a ha targetLabel z hz,
    sub_zero] at h
  exact h.symm

/-- The explicit fine-stage correction is invariant when its two actual
face labels translate equivariantly. -/
theorem fineStage_carry_primitive_invariant {G V : Type*} [Group G] [MulAction G V]
    (p k : ℕ) (χ : G → ZMod p) (a b : V → ZMod p)
    (ha : ∀ g v, a (g • v)=a v+χ g) (hb : ∀ g v, b (g • v)=b v+χ g)
    (g : G) (z : OrderedListChain V) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListChainMap (g • ·) z) =
      evalListCochain (listCarryPrimitive p k a b) z := by
  rw [evalListCochain_vertexMap]
  congr 2
  funext l
  exact listCarryPrimitive_map p k a b a b (g • ·) (χ g) (ha g) (hb g) l

end AsymptoticSierksma
