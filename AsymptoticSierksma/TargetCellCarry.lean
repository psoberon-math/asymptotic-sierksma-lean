module
public import AsymptoticSierksma.TargetFaceLabels
public import AsymptoticSierksma.ListCochainChains
public import AsymptoticSierksma.BarycentricCellChains
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Actual descending subdivision words, converted to genuine face vertices,
have zero target carry cup value in the counted top degree. -/
theorem targetCarry_barycentricWord_zero {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (2*k+1) w) :
    listCarryCochain p k (fun s => label (selectorFaceImage K a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listCarryCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply selectorFaceImage_carry_zero p k hdim K a ha label
  intro i j hij
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target carry cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem targetCarry_cellBarycentricChainMap_zero {V B : Type*}
    [Fintype V] [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (2*k+1)) :
    evalListCochain (listCarryCochain p k (fun s => label (selectorFaceImage K a ha s)))
      (cellBarycentricChainMap K fallback (2*k+1) z) = 0 := by
  classical
  let φ := listCarryCochain p k (fun s => label (selectorFaceImage K a ha s))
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
  apply targetCarry_barycentricWord_zero p k hdim K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
