module
public import AsymptoticSierksma.BarycentricCellChains
public import AsymptoticSierksma.EquivariantRefinement

@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
namespace AsymptoticSierksma

lemma barycentricWord_faces_valid_of_cell {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (l : List V) (hl : IsOrderedComplexWord K l)
    (n : ℕ) (w : List (Finset V)) (hw : IsBarycentricWord (@List.toFinset V (Classical.decEq V) l) n w) :
    ∀ s∈w,s∈K := by
  classical
  intro s hs
  rcases hl.2 with he | hface
  · have hempty : l.toFinset=∅ := by simp [he]
    have hsub := (hw.2.2 s hs).2
    rw [hempty] at hsub
    exact False.elim ((hw.2.2 s hs).1.ne_empty (Finset.subset_empty.mp hsub))
  · exact barycentricWord_faces_valid K l.toFinset hface n w hw s hs

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- The actual signed cell subdivision is equivariant on all valid chains,
even though its irrelevant fallback choice need not be equivariant. -/
theorem cellBarycentricChainMap_equivariant (K : EquivariantGeometricComplex G E)
    (fallback : BarycentricVertex K.geometry.complex) (n : ℕ)
    (z : OrderedListChain K.geometry.Vertex) (hz : z∈orderedComplexChains K.geometry.complex n)
    (g : G) :
    orderedListChainMap (fun x : K.subdivide.geometry.Vertex => g • x)
      (cellBarycentricChainMap K.geometry.complex fallback n z) =
    cellBarycentricChainMap K.geometry.complex fallback n
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x) z) := by
  classical
  letI := barycentricVertexMulAction K.geometry.complex K.face_stable
  have haction (u : BarycentricVertex K.geometry.complex) : (g • u).val = g • u.val := rfl
  letI : DecidableEq K.geometry.Vertex := Classical.decEq _
  change orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)
      (cellBarycentricChainMap K.geometry.complex fallback n z) = _
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)).comp
      (cellBarycentricChainMap K.geometry.complex fallback n))
    ((cellBarycentricChainMap K.geometry.complex fallback n).comp
      (orderedListChainMap (fun x : K.geometry.Vertex => g • x)))
    {l | l.length=n ∧ IsOrderedComplexWord K.geometry.complex l} z hz
  intro l hl
  dsimp only [LinearMap.comp_apply]
  change orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)
      (orderedListChainMap (faceVertex K.geometry.complex fallback)
        (barycentricChainMap K.geometry.Vertex n (Finsupp.single l 1))) =
    orderedListChainMap (faceVertex K.geometry.complex fallback)
      (barycentricChainMap K.geometry.Vertex n
        (orderedListChainMap (fun x : K.geometry.Vertex => g • x) (Finsupp.single l 1)))
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul]
  have hnat := barycentricChainMap_natural (fun x : K.geometry.Vertex => g • x) n
    (Finsupp.single l 1)
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul] at hnat
  rw [←hnat]
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K.geometry.complex => g • x)).comp
      (orderedListChainMap (faceVertex K.geometry.complex fallback)))
    ((orderedListChainMap (faceVertex K.geometry.complex fallback)).comp
      (orderedListChainMap (Finset.image (fun x : K.geometry.Vertex => g • x))))
    {w | IsBarycentricWord l.toFinset n w} _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid := barycentricWord_faces_valid_of_cell K.geometry.complex l hl.2 n w hw s hs
  have hvalidg : s.image (fun x => g • x)∈K.geometry.complex := by
    convert K.face_stable g s hvalid using 1 <;> ext x <;> simp [Finset.smul_finset_def]
  apply Subtype.ext
  dsimp only [Function.comp_apply]
  rw [haction]
  rw [faceVertex_val _ _ _ hvalid,faceVertex_val _ _ _ hvalidg]
  ext x
  simp [Finset.smul_finset_def]

end AsymptoticSierksma
