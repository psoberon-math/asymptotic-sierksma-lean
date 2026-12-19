module
public import AsymptoticSierksma.AffineDiskGridExtension
public import AsymptoticSierksma.AffineDiskGridCupBridge
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The degree-zero coordinate on an arbitrary mesh is normalized at the two
endpoints, even if the mesh size itself is zero in the coefficient field. -/
def affineGridEndpointValue {F : Type*} [Field F] (L : ℕ) (a : Fin (L+1)) : F :=
  if a=Fin.last L then 1 else 0

theorem affineGridEndpointValue_normalized {F : Type*} [Field F] {L : ℕ} (hL : 0<L) :
    affineGridEndpointValue (F:=F) L (Fin.last L) - affineGridEndpointValue L 0 = 1 := by
  have h : (0:Fin (L+1)) ≠ Fin.last L := fun he => (Nat.ne_of_gt hL).symm (congrArg Fin.val he)
  simp [affineGridEndpointValue,h]

/-- One relative primitive on the genuine grid cells suffices. Extension by
zero handles other words before slanting, so cyclic invariance holds on all
lower-dimensional input faces, including ones with no bad top coface. -/
theorem affineGridSlant_of_cell_primitive {n r p d : ℕ} [Fact p.Prime] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) (t : Fin (n+1) → ZMod p) (m L q : ℕ)
    (b : Fin (L+1) → ZMod p) (hb : b (Fin.last L)-b 0=1)
    (u : TupleCochain (ZMod p) (Fin (m+1) × ZMod p) m) :
    letI := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
    letI := Classical.decEq (affineGridCubeSlots L (Fin (m+1)×ZMod p) q)
    let K := affineGridBadComplex (r:=r) (d:=d) f t m L q
    ∀ (hK : ∀(g:Multiplicative (ZMod p)) s,s∈K→g • s∈K)
      (P : OrderedListChain _ →ₗ[ℤ] ZMod p),
      (∀(g:Multiplicative (ZMod p)) c,c∈orderedComplexChains K (m+q)→P (orderedListChainMap (g • ·) c)=P c) →
      (∀c,c∈orderedComplexChains K (m+q+1) →
        evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) c=P (orderedListBoundary _ c)) →
      (∀j c,c∈orderedComplexChains K (m+q) →
        c∈orderedListSupported _ (m+q) (affineGridSideSet L q j) →P c=0) →
      ∃ φ : List (Fin (m+1)×ZMod p)→ZMod p,
        (∀(g:ZMod p) l,φ (l.map (fun v => (v.1,v.2+g)))=φ l) ∧
        ∀σ:OrderedJoinFace m m (ZMod p),affineDiskBadFace (r:=r) d f t m σ →
          tupleListCochain (m+1) u σ.vertexWord=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  letI := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
  intro K hK P hinv hboundary hside
  let Ψ := affineExtendCell K (m+q) P
  have hΨside : AffineGridCubeRelative L q Ψ := affineExtendCell_relative L q (m+q) K P hside
  refine ⟨affineGridSlantListPrimitive L m q Ψ,?_,?_⟩
  · intro g l
    apply affineGridSlantListPrimitive_invariant
    intro z
    have hmap : (fun v : affineGridCubeSlots L (Fin (m+1)×ZMod p) q => Multiplicative.ofAdd g • v) =
        affineGridCubeMap L (fun v : Fin (m+1)×ZMod p => (v.1,v.2+g)) q :=
      funext (affineGridCube_smul_eq_map L q (Multiplicative.ofAdd g))
    rw [←hmap]
    exact affineExtendCell_invariant K hK _ P hinv _ _
  · intro σ hbad
    let c := Finsupp.single σ.vertexWord (1:ℤ)
    let z := affineGridCubePrism L q c
    have hz : z∈orderedComplexChains K (m+q+1) :=
      affineGridBadComplex_prism_mem f t m L q σ hbad
    have he : evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) z =
        Ψ (orderedListBoundary _ z) := by
      rw [hboundary z hz]
      exact (affineExtendCell_eq K _ P _ (orderedComplexChains_boundary K _ _ hz)).symm
    have h := affineGridCube_descend_relative_primitive L m q b hb u Ψ hΨside c
      (Finsupp.single_mem_supported ℤ 1 σ.vertexWord_length) he
    simp only [c,evalListCochain_single,one_smul,orderedListBoundary_single] at h
    rwa [eval_affineGridSlantListPrimitive]
end AsymptoticSierksma
