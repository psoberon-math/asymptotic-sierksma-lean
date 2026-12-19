module
public import AsymptoticSierksma.LocalCharacterPrimitive
public import AsymptoticSierksma.CarryTupleFactors
public import AsymptoticSierksma.AffineDiskFixedLabels
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The actual union of the moving chart subcomplexes. -/
def finiteChartUnion {V Q : Type*} (K : Q→PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {s | ∃j,s∈K j}
  isRelLowerSet_faces := by
    rintro s ⟨j,hj⟩
    exact ⟨((K j).isRelLowerSet_faces hj).1,
      fun t hts ht=>⟨j,((K j).isRelLowerSet_faces hj).2 hts ht⟩⟩

theorem finiteChartUnion_stable {G V Q : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (K : Q→PreAbstractSimplicialComplex V)
    (hK : ∀j (g:G) s,s∈K j →g • s∈K j) (g:G) (s:Finset V)
    (hs:s∈finiteChartUnion K) : g • s∈finiteChartUnion K := by
  obtain ⟨j,hj⟩:=hs
  exact ⟨j,hK j g s hj⟩

/-- The actual ordered family of moving-character factors, with simplified
cohomological degree for its product with the fixed-coordinate factors. -/
def affineMovingTupleProduct {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→V→ZMod p) : TupleCochain (ZMod p) V (2*n+2) :=
  affineTupleDegreeTransport (by omega)
    (uniformTupleCup 1 (n+1) (fun j=>carryTupleFactor p (label j)))

theorem affineMovingTupleProduct_closed {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→V→ZMod p) :
    tupleCoboundary (ZMod p) V (2*n+2) (affineMovingTupleProduct p n label)=0 := by
  funext c
  rw [affineMovingTupleProduct,affineTupleDegreeTransport_boundary,
    uniformTupleCup_closed 1 (n+1) _ (fun j=>carryTupleFactor_closed p (label j))]
  rfl

theorem affineMovingTupleProduct_invariant {G V : Type*} [Group G] [MulAction G V]
    (p n : ℕ) [Fact p.Prime] (χ : Fin (n+1)→G→ZMod p)
    (label : Fin (n+1)→V→ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g) :
    TupleInvariant G (affineMovingTupleProduct p n label) := by
  intro g c
  exact uniformTupleCup_invariant 1 (n+1) _
    (fun j=>carryTupleFactor_invariant p (χ j) (label j) (hlabel j)) g
    (fun i=>c ⟨i.val,by omega⟩)

theorem affineMovingTupleProduct_ofFn {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→V→ZMod p) (c : Fin (2*n+3)→V) :
    uniformListCup 1 (n+1) (fun j=>carryTupleFactor p (label j)) (List.ofFn c)=
      affineMovingTupleProduct p n label c := by
  rw [uniformListCup,tupleListCochain_ofFn_full_segment _ _ _ (by omega)]
  unfold affineMovingTupleProduct affineTupleDegreeTransport
  congr 1
  funext i
  apply congrArg c
  apply Fin.ext
  simp [tupleSegment]

/-- Actual equivariant polygon maps on the moving charts construct the
moving-product primitive. No local primitive or cohomology premise is assumed. -/
theorem exists_affine_moving_chart_tuple_primitive {G V : Type*}
    [Group G] [MulAction G V] [Fintype V] [Nonempty V] [DecidableEq V]
    (p n : ℕ) [Fact p.Prime] (hp:2<p)
    (K : Fin (n+1)→PreAbstractSimplicialComplex V)
    (hK : ∀j (g:G) s,s∈K j →g • s∈K j)
    (hfree : ∀j (g:G) s,s∈K j →g • s=s →g=1)
    (χ : Fin (n+1)→G→ZMod p) (label q : Fin (n+1)→V→ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g)
    (hq : ∀j s,s∈K j →s.image (q j)∈polygonComplex p)
    (hqeq : ∀j g v,q j (g • v)=q j v+χ j g) :
    ∃a : TupleCochain (ZMod p) V (2*n+1), TupleInvariant G a ∧
      ∀c,Function.Injective c →tupleCarrier c∈finiteChartUnion K →
        tupleCoboundary (ZMod p) V (2*n+1) a c=affineMovingTupleProduct p n label c := by
  classical
  have hlocal := fun j=>exists_local_polygon_list_primitive p hp (χ j) (K j)
    (hK j) (hfree j) (label j) (hlabel j) (q j) (hq j) (hqeq j)
  choose φ hφinv hφ using hlocal
  obtain ⟨P,hPinv,hP⟩:=exists_relative_carry_product_primitive p n (finiteChartUnion K) K
    hK (fun _ h=>h) χ label hlabel φ
    (fun j l hl hcell=>(hφ j l hl hcell).symm) hφinv
  refine ⟨tupleFromList (2*n+1) P,?_,?_⟩
  · intro g c
    change P (List.ofFn (fun i=>g • c i))=P (List.ofFn c)
    simpa only [List.map_ofFn,Function.comp_def] using hPinv g (List.ofFn c)
  · intro c hci hcK
    rw [tupleFromList_coboundary,hP _ (by simp),affineMovingTupleProduct_ofFn]
    refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
    convert hcK using 1
    ext v
    letI : DecidableEq V := Classical.decEq V
    rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]

end AsymptoticSierksma
