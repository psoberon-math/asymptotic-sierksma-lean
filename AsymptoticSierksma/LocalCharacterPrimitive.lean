module
public import AsymptoticSierksma.CharacterPrimitiveDescent
public import AsymptoticSierksma.PolygonFaceLabel
public import AsymptoticSierksma.IteratedCellChains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

theorem cellSubdivision_equivariant {G V : Type*} [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V]
    (K : PreAbstractSimplicialComplex V) (hK : ∀g:G,∀s∈K,g • s∈K)
    (fallback : BarycentricVertex K) (n : ℕ)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K n)
    (g : G) :
    letI := barycentricVertexMulAction K hK
    orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (cellBarycentricChainMap K fallback n z) =
    cellBarycentricChainMap K fallback n
      (orderedListChainMap (fun x : V => g • x) z) := by
  classical
  letI := barycentricVertexMulAction K hK
  have haction (u : BarycentricVertex K) : (g • u).val = g • u.val := rfl
  letI : DecidableEq V := Classical.decEq _
  change orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (cellBarycentricChainMap K fallback n z) = _
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K => g • x)).comp
      (cellBarycentricChainMap K fallback n))
    ((cellBarycentricChainMap K fallback n).comp
      (orderedListChainMap (fun x : V => g • x)))
    {l | l.length=n ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  dsimp only [LinearMap.comp_apply]
  change orderedListChainMap (fun x : BarycentricVertex K => g • x)
      (orderedListChainMap (faceVertex K fallback)
        (barycentricChainMap V n (Finsupp.single l 1))) =
    orderedListChainMap (faceVertex K fallback)
      (barycentricChainMap V n
        (orderedListChainMap (fun x : V => g • x) (Finsupp.single l 1)))
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul]
  have hnat := barycentricChainMap_natural (fun x : V => g • x) n
    (Finsupp.single l 1)
  simp only [orderedListChainMap_single,barycentricChainMap_single,one_smul] at hnat
  rw [←hnat]
  apply orderedListMaps_eq_of_supported
    ((orderedListChainMap (fun x : BarycentricVertex K => g • x)).comp
      (orderedListChainMap (faceVertex K fallback)))
    ((orderedListChainMap (faceVertex K fallback)).comp
      (orderedListChainMap (Finset.image (fun x : V => g • x))))
    {w | IsBarycentricWord l.toFinset n w} _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [LinearMap.comp_apply,orderedListChainMap_single,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid := barycentricWord_faces_valid_of_cell K l hl.2 n w hw s hs
  have hvalidg : s.image (fun x => g • x)∈K := by
    convert hK g s hvalid using 1 <;> ext x <;> simp [Finset.smul_finset_def]
  apply Subtype.ext
  dsimp only [Function.comp_apply]
  rw [haction]
  rw [faceVertex_val _ _ _ hvalid,faceVertex_val _ _ _ hvalidg]
  ext x
  simp [Finset.smul_finset_def]

/-- An actual equivariant simplicial map into the polygon supplies a local
primitive of the degree-two character carry. The invariant subcomplex may be
empty. Only genuine cells enter the conclusion, and the primitive is obtained
by explicit subdivision, least-lift correction and chain homotopy. -/
theorem exists_local_polygon_list_primitive {G V : Type*} [Group G]
    [Fintype V] [Nonempty V] [DecidableEq V] [MulAction G V]
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (χ : G→ZMod p)
    (K : PreAbstractSimplicialComplex V) (hK : ∀g:G,∀s∈K,g • s∈K)
    (hfree : ∀(g:G) (s:Finset V),s∈K → g • s=s → g=1)
    (sourceLabel : V→ZMod p) (hsource : ∀(g:G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (a : V→ZMod p) (ha : ∀s∈K,s.image a∈polygonComplex p)
    (haeq : ∀(g:G) v,a (g • v)=a v+χ g) :
    ∃φ : List V→ZMod p,
      (∀(g:G) l,l.length=2 → IsOrderedComplexWord K l → φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=3 → IsOrderedComplexWord K l →
        listCarryCochain p 1 sourceLabel l=evalListCochain φ (orderedListBoundaryWord l) := by
  classical
  letI : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  by_cases hne : Nonempty (BarycentricVertex K)
  · let fallback : BarycentricVertex K := Classical.choice hne
    letI := barycentricVertexMulAction K hK
    let targetLabel : BarycentricVertex K→ZMod p :=
      fun s=>polygonFaceLabel p (simplicialFaceImage K (polygonComplex p) a ha s)
    have htarget : ∀(g:G) s,targetLabel (g • s)=targetLabel s+χ g := by
      intro g s
      have himage : simplicialFaceImage K (polygonComplex p) a ha (g • s)=
          polygonFaceTranslate p (χ g) (simplicialFaceImage K (polygonComplex p) a ha s) := by
        apply Subtype.ext
        change (g • s.val).image a=(s.val.image a).image (fun x=>χ g+x)
        simp only [Finset.smul_finset_def,Finset.image_image]
        congr 1
        funext v
        exact (haeq g v).trans (add_comm _ _)
      exact (congrArg (polygonFaceLabel p) himage).trans
        (polygonFaceLabel_translate p hp (χ g) _)
    obtain ⟨L,hLmem,hL⟩ := exists_equivariant_face_selector K hK hfree
    obtain ⟨Φ,hinv,hprimitive⟩ := character_carry_primitive_of_subdivision p 0 χ K
      (cellBarycentricChainMap K fallback)
      (cellBarycentricChainMap_boundary K fallback)
      (cellBarycentricChainMap_empty K fallback 1)
      (fun g n z hz=>cellSubdivision_equivariant K hK fallback n z hz g)
      L hL sourceLabel targetLabel hsource htarget (by
        intro z hz
        exact smallTargetCarry_cellBarycentricChainMap_zero p 1 (polygonComplex p)
          (polygonComplex_card_le p) K fallback a ha (polygonFaceLabel p) z hz)
    let φ := fun l=>Φ (Finsupp.single l 1)
    have heval : evalListCochain φ=Φ := by
      ext l
      simp [φ,Finsupp.lsingle_apply]
    refine ⟨φ,?_,?_⟩
    · intro g l hl hcell
      simpa only [orderedListChainMap_single] using hinv g (Finsupp.single l 1)
        (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
    · intro l hl hcell
      have h := hprimitive (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 ⟨hl,hcell⟩)
      simpa only [evalListCochain_single,one_smul,orderedListBoundary_single,heval] using h
  · refine ⟨0,by simp,?_⟩
    intro l hl hcell
    rcases hcell.2 with he | hface
    · simp [he] at hl
    · exact False.elim (hne ⟨⟨@List.toFinset V (Classical.decEq V) l,hface⟩⟩)

/-- A local binary character chart has a constant sign label on each actual
simplex. Its vertex-label correction already gives the degree-one primitive;
no further subdivision or homotopy is needed for this zero-dimensional target. -/
theorem exists_local_binary_list_primitive {G V : Type*} [Group G] [MulAction G V]
    (χ : G→ZMod 2) (K : PreAbstractSimplicialComplex V)
    (sourceLabel : V→ZMod 2) (hsource : ∀(g:G) v,sourceLabel (g • v)=sourceLabel v+χ g)
    (a : V→ZMod 2) (ha : ∀s∈K,(s.image a).card≤1)
    (haeq : ∀(g:G) v,a (g • v)=a v+χ g) :
    ∃φ : List V→ZMod 2,
      (∀(g:G) l,l.length=1 → IsOrderedComplexWord K l → φ (l.map (g • ·))=φ l) ∧
      ∀l,l.length=2 → IsOrderedComplexWord K l →
        listSignCochain 1 sourceLabel l=evalListCochain φ (orderedListBoundaryWord l) := by
  classical
  refine ⟨listSignPrimitive 0 a sourceLabel,?_,?_⟩
  · intro g l _ _
    exact listSignPrimitive_map 0 a sourceLabel a sourceLabel (g • ·) (χ g) (haeq g) (hsource g) l
  · intro l hl hcell
    have hz : listSignCochain 1 a l=0 := by
      obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
      have hface : (@List.toFinset V (Classical.decEq V) (List.ofFn w))∈K := by
        rcases hcell.2 with he | hface
        · have he' := congrArg List.length he
          simp at he'
        · exact hface
      have heq : a (w 0)=a (w 1) := by
        apply Finset.card_le_one.mp (ha _ hface)
        · exact Finset.mem_image.mpr ⟨w 0,by simp,rfl⟩
        · exact Finset.mem_image.mpr ⟨w 1,by simp,rfl⟩
      unfold listSignCochain
      rw [tupleListCochain_ofFn]
      simp [signCupCoefficient,signEdge,heq]
    have h := listSignPrimitive_coboundary_all 0 a sourceLabel l
    rw [hz,sub_zero] at h
    exact h.symm

end AsymptoticSierksma
