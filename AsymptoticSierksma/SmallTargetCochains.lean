module
public import AsymptoticSierksma.BinaryTargetCell
public import AsymptoticSierksma.TargetCellCarry
public import AsymptoticSierksma.PolygonCircle
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The actual image face of an arbitrary finite simplicial vertex map. -/
def simplicialFaceImage {V W : Type*} [DecidableEq W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) : BarycentricVertex K→BarycentricVertex T :=
  fun s=>⟨s.val.image a,ha s.val s.property⟩

theorem simplicialFaceImage_mono {V W : Type*} [DecidableEq W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (a : V→W) (ha : ∀s∈K,s.image a∈T)
    (s t : BarycentricVertex K) (h : s.val⊆t.val) :
    (simplicialFaceImage K T a ha s).val⊆(simplicialFaceImage K T a ha t).val :=
  Finset.image_subset_image h

/-- A genuine low-dimensional target annihilates the actual carry cup on
descending face chains, including repeated image faces. -/
theorem smallTarget_antitone_carry_zero {W : Type*} (p k : ℕ) [NeZero p]
    (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (label : BarycentricVertex T→ZMod p)
    (s : Fin (2*k+1)→BarycentricVertex T) (hs : Antitone (fun i=>(s i).val)) :
    carryCupCoefficient p k (fun i=>label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq (2*k) (fun i=>(s i).val) hs
    (fun i=>(T.isRelLowerSet_faces (s i).property).1) (fun i=>hcard _ (s i).property)
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

/-- The degree-one version needed for local binary character targets. -/
theorem smallTarget_antitone_sign_zero {W : Type*} (n : ℕ)
    (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (label : BarycentricVertex T→ZMod 2)
    (s : Fin (n+1)→BarycentricVertex T) (hs : Antitone (fun i=>(s i).val)) :
    signCupCoefficient n (fun i=>label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq n (fun i=>(s i).val) hs
    (fun i=>(T.isRelLowerSet_faces (s i).property).1) (fun i=>hcard _ (s i).property)
  exact binarySignCup_adjacent_zero n _ j (congrArg label (Subtype.ext hj))

/-- In particular the actual polygon target kills the degree-two carry. -/
theorem polygon_antitone_carry_zero (p : ℕ) [NeZero p]
    (label : BarycentricVertex (polygonComplex p)→ZMod p)
    (s : Fin 3→BarycentricVertex (polygonComplex p)) (hs : Antitone (fun i=>(s i).val)) :
    carryCupCoefficient p 1 (fun i=>label (s i))=0 :=
  smallTarget_antitone_carry_zero p 1 (polygonComplex p) (polygonComplex_card_le p) label s hs

/-- Image faces commute with a genuine equivariant simplicial map. -/
theorem simplicialFaceImage_equivariant {G V W : Type*} [Group G]
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G W]
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (hK : ∀g:G,∀s∈K,g • s∈K) (hT : ∀g:G,∀s∈T,g • s∈T)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) (haeq : ∀g:G,∀v,a (g • v)=g • a v) :
    letI := barycentricVertexMulAction K hK
    letI := barycentricVertexMulAction T hT
    ∀(g:G) s,simplicialFaceImage K T a ha (g • s)=g • simplicialFaceImage K T a ha s := by
  letI := barycentricVertexMulAction K hK
  letI := barycentricVertexMulAction T hT
  intro g s
  apply Subtype.ext
  change (g • s.val).image a=g • (s.val.image a)
  simp only [Finset.smul_finset_def,Finset.image_image]
  congr 1
  funext v
  exact haeq g v

/-- Any equivariant target face label pulls back through its actual character,
even when that character has kernel in the source group. -/
theorem simplicialFaceLabel_equivariant {G V W : Type*} [Group G]
    [DecidableEq V] [DecidableEq W] [MulAction G V] [MulAction G W]
    (p : ℕ) (χ : G→ZMod p)
    (K : PreAbstractSimplicialComplex V) (T : PreAbstractSimplicialComplex W)
    (hK : ∀g:G,∀s∈K,g • s∈K) (hT : ∀g:G,∀s∈T,g • s∈T)
    (a : V→W) (ha : ∀s∈K,s.image a∈T) (haeq : ∀g:G,∀v,a (g • v)=g • a v)
    (label : BarycentricVertex T→ZMod p)
    (heq : letI := barycentricVertexMulAction T hT
      ∀(g:G) s,label (g • s)=label s+χ g) :
    letI := barycentricVertexMulAction K hK
    ∀(g:G) s,label (simplicialFaceImage K T a ha (g • s))=
      label (simplicialFaceImage K T a ha s)+χ g := by
  letI := barycentricVertexMulAction K hK
  letI := barycentricVertexMulAction T hT
  intro g s
  rw [simplicialFaceImage_equivariant K T hK hT a ha haeq,heq]

theorem smallTargetCarry_barycentricWord_zero {V W : Type*} [Fintype V] [DecidableEq W]
    (p k : ℕ) [NeZero p] (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod p)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (2*k+1) w) :
    listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply smallTarget_antitone_carry_zero p k T hcard label
  intro i j hij
  apply simplicialFaceImage_mono K T a ha
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target carry cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem smallTargetCarry_cellBarycentricChainMap_zero {V W : Type*}
    [Fintype V] [DecidableEq W]
    (p k : ℕ) [NeZero p] (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤2*k)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod p)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*k+1)) :
    evalListCochain (listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s)))
      (cellBarycentricChainMap K fallback (2*k+1) z) = 0 := by
  classical
  let φ := listCarryCochain p k (fun s => label (simplicialFaceImage K T a ha s))
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (cellBarycentricChainMap K fallback (2*k+1)))
    {l | l.length=2*k+1 ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [LinearMap.comp_apply,cellBarycentricChainMap,barycentricChainMap_single,one_smul]
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (orderedListChainMap (faceVertex K fallback)))
    {w | IsBarycentricWord l.toFinset (2*k+1) w} _
    (barycentricChainWord_supported (2*k+1) l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,evalListCochain_single,one_smul]
  apply smallTargetCarry_barycentricWord_zero p k T hcard K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

theorem smallTargetSign_barycentricWord_zero {V W : Type*} [Fintype V] [DecidableEq W]
    (n : ℕ) (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod 2)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (n+1) w) :
    listSignCochain n (fun s => label (simplicialFaceImage K T a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply smallTarget_antitone_sign_zero n T hcard label
  intro i j hij
  apply simplicialFaceImage_mono K T a ha
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target sign cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem smallTargetSign_cellBarycentricChainMap_zero {V W : Type*}
    [Fintype V] [DecidableEq W]
    (n : ℕ) (T : PreAbstractSimplicialComplex W) (hcard : ∀s∈T,s.card≤n)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → W)
    (ha : ∀ s ∈ K, s.image a ∈ T)
    (label : BarycentricVertex (T) → ZMod 2)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    evalListCochain (listSignCochain n (fun s => label (simplicialFaceImage K T a ha s)))
      (cellBarycentricChainMap K fallback (n+1) z) = 0 := by
  classical
  let φ := listSignCochain n (fun s => label (simplicialFaceImage K T a ha s))
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (cellBarycentricChainMap K fallback (n+1)))
    {l | l.length=n+1 ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [LinearMap.comp_apply,cellBarycentricChainMap,barycentricChainMap_single,one_smul]
  apply listChainMap_zero_of_supported
    ((evalListCochain φ).comp (orderedListChainMap (faceVertex K fallback)))
    {w | IsBarycentricWord l.toFinset (n+1) w} _
    (barycentricChainWord_supported (n+1) l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,evalListCochain_single,one_smul]
  apply smallTargetSign_barycentricWord_zero n T hcard K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
