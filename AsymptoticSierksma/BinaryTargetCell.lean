module
public import AsymptoticSierksma.BinaryTargetSign
public import AsymptoticSierksma.SignListCochains
public import AsymptoticSierksma.ListCochainChains
public import AsymptoticSierksma.BarycentricCellChains
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Actual descending subdivision words, converted to genuine face vertices,
have zero target sign cup value in the counted top degree. -/
theorem targetSign_barycentricWord_zero {V B : Type*} [Fintype V] [DecidableEq B] [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod 2)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (S : Finset V) (hS : S∈K) (w : List (Finset V))
    (hw : IsBarycentricWord S (n+1) w) :
    listSignCochain n (fun s => label (selectorFaceImage K a ha s))
      (w.map (faceVertex K fallback)) = 0 := by
  classical
  obtain ⟨v,rfl⟩ := exists_ofFn_of_length w hw.1
  have hv (i) : v i∈K := barycentricWord_faces_valid K S hS _ _ hw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply]
  apply selectorFaceImage_sign_zero n hdim K a ha label
  intro i j hij
  simp only [faceVertex_val K fallback _ (hv _)]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact Finset.Subset.refl _
  · exact (List.pairwise_ofFn.mp hw.2.1 hij).le

/-- The actual signed barycentric subdivision map is annihilated by the
actual target sign cup cochain. All lists in its support are handled,
including selector images with repeated faces. -/
theorem targetSign_cellBarycentricChainMap_zero {V B : Type*}
    [Fintype V] [DecidableEq B] [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (a : V → B × ZMod 2)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    evalListCochain (listSignCochain n (fun s => label (selectorFaceImage K a ha s)))
      (cellBarycentricChainMap K fallback (n+1) z) = 0 := by
  classical
  let φ := listSignCochain n (fun s => label (selectorFaceImage K a ha s))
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
  apply targetSign_barycentricWord_zero n hdim K fallback a ha label l.toFinset _ w hw
  rcases hl.2.2 with he | hface
  · have hh := hl.1
    simp only [he,List.length_nil] at hh
    omega
  · exact hface

end AsymptoticSierksma
