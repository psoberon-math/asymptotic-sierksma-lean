module
public import AsymptoticSierksma.BarycentricChainNaturality
public import AsymptoticSierksma.BarycentricRefinement

/-! Signed subdivision into the actual vertices of a finite face complex.
The auxiliary fallback is never used on a genuine subdivision term. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {V : Type*} [Fintype V]

def faceVertex (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (s : Finset V) : BarycentricVertex K := by
  classical
  exact if h : s ∈ K then ⟨s,h⟩ else fallback

theorem faceVertex_val (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (s : Finset V) (hs : s ∈ K) : (faceVertex K fallback s).val = s := by
  simp [faceVertex,hs]

def cellBarycentricChainMap (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain (BarycentricVertex K) := by
  classical
  exact (orderedListChainMap (faceVertex K fallback)).comp (barycentricChainMap V n)

theorem cellBarycentricChainMap_boundary (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V) :
    orderedListBoundary (BarycentricVertex K) (cellBarycentricChainMap K fallback (n+1) z) =
      cellBarycentricChainMap K fallback n (orderedListBoundary V z) := by
  classical
  simp only [cellBarycentricChainMap, LinearMap.comp_apply,
    ← orderedListChainMap_boundary, barycentricChainMap_boundary]

/-- Augmented valid ordered cells; the empty generator is retained in degree -1. -/
def IsOrderedComplexWord (K : PreAbstractSimplicialComplex V) (l : List V) : Prop := by
  classical
  exact l.Nodup ∧ (l=[] ∨ l.toFinset ∈ K)

theorem barycentricWord_faces_valid (K : PreAbstractSimplicialComplex V)
    (S : Finset V) (hS : S ∈ K) (n : ℕ) (w : List (Finset V))
    (hw : IsBarycentricWord S n w) : ∀ s∈w, s∈K := by
  intro s hs
  exact (K.isRelLowerSet_faces hS).2 (hw.2.2 s hs).2 (hw.2.2 s hs).1

/-- A genuine descending face-chain becomes a genuine subdivision cell.
In particular, no fallback vertex occurs in this conversion. -/
theorem barycentricWord_to_cell (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (S : Finset V) (hS : S ∈ K)
    (n : ℕ) (w : List (Finset V)) (hw : IsBarycentricWord S n w) :
    IsOrderedComplexWord (barycentricSubdivision K).toPreAbstractSimplicialComplex
      (w.map (faceVertex K fallback)) := by
  classical
  letI : DecidableEq (BarycentricVertex K) := Classical.decEq _
  have hvalid := barycentricWord_faces_valid K S hS n w hw
  have hval (s) (hs : s∈w) : (faceVertex K fallback s).val=s := faceVertex_val K fallback s (hvalid s hs)
  have hnd : w.Nodup := hw.2.1.imp (fun h => ne_of_gt h)
  refine ⟨hnd.map_on ?_, ?_⟩
  · intro s hs t ht he
    have hh := congrArg Subtype.val he
    simpa only [hval s hs,hval t ht] using hh
  · by_cases hnil : w=[]
    · exact Or.inl (by simp [hnil])
    · right
      refine ⟨?_,?_⟩
      · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil w hnil
        exact ⟨faceVertex K fallback s, List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)⟩
      · intro s hs t ht hne
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
        have hab : a≠b := fun he => hne (congrArg (faceVertex K fallback) he)
        letI : Std.Symm (fun s t : Finset V => s⊆t ∨ t⊆s) := ⟨fun _ _ h => h.symm⟩
        have hp : w.Pairwise (fun s t => s⊆t ∨ t⊆s) := hw.2.1.imp (fun h => Or.inr h.le)
        have hrel := hp.forall ha hb hab
        simpa only [hval a ha,hval b hb] using hrel


/-- Integral augmented chains supported on actual ordered cells of a fixed length. -/
def orderedComplexChains (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Submodule ℤ (OrderedListChain V) :=
  Finsupp.supported ℤ ℤ {l | l.length=n ∧ IsOrderedComplexWord K l}

theorem IsOrderedComplexWord.sublist (K : PreAbstractSimplicialComplex V)
    {l m : List V} (hl : IsOrderedComplexWord K l) (hm : m.Sublist l) :
    IsOrderedComplexWord K m := by
  classical
  refine ⟨hm.nodup hl.1,?_⟩
  rcases hl.2 with rfl | hl
  · exact Or.inl (List.sublist_nil.mp hm)
  · by_cases he : m=[]
    · exact Or.inl he
    · right
      apply (K.isRelLowerSet_faces hl).2
      · intro v hv
        exact List.mem_toFinset.mpr (hm.subset (List.mem_toFinset.mp hv))
      · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil m he
        exact ⟨v,List.mem_toFinset.mpr hv⟩

/-- Signed boundary stays on genuine cells and lowers their exact length. -/
theorem orderedComplexChains_boundary (K : PreAbstractSimplicialComplex V)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1)) :
    orderedListBoundary V z∈orderedComplexChains K n := by
  apply orderedListMap_mem_of_supported (orderedListBoundary V)
    {l | l.length=n+1 ∧ IsOrderedComplexWord K l} _ z hz
  intro l hl
  rw [orderedListBoundary_single,one_smul]
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) (orderedListBoundaryWord_sublist l)
  intro m hm
  exact ⟨by have := hl.1; have := hm.1; omega, hl.2.sublist K hm.2⟩

/-- Signed subdivision lands on actual subdivision cells of the same length. -/
theorem cellBarycentricChainMap_supported (K : PreAbstractSimplicialComplex V)
    (fallback : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V)
    (hz : z∈orderedComplexChains K n) :
    cellBarycentricChainMap K fallback n z∈
      orderedComplexChains (barycentricSubdivision K).toPreAbstractSimplicialComplex n := by
  classical
  letI : Fintype (BarycentricVertex K) := Fintype.ofFinite _
  apply orderedListMap_mem_of_supported (cellBarycentricChainMap K fallback n)
    {l | l.length=n ∧ IsOrderedComplexWord K l} _ z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMap_mem_of_supported (orderedListChainMap (faceVertex K fallback))
    {w | IsBarycentricWord l.toFinset n w} _ _ (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  rcases hl.2.2 with he | hface
  · have hn : n=0 := by rw [he] at hl; exact hl.1.symm
    have hwempty : w=[] := List.length_eq_zero_iff.mp (by have := hw.1; omega)
    subst w
    exact ⟨by simp,Or.inl rfl⟩
  · exact barycentricWord_to_cell K fallback l.toFinset hface n w hw

/-- Agreement on the generators in the actual support gives equality. -/
theorem orderedListMaps_eq_of_supported {A B : Type*}
    (L M : OrderedListChain A →ₗ[ℤ] OrderedListChain B) (P : Set (List A))
    (z : OrderedListChain A) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P,L (Finsupp.single l 1)=M (Finsupp.single l 1)) : L z=M z := by
  have he : (L-M) z∈(⊥ : Submodule ℤ (OrderedListChain B)) := by
    apply orderedListMap_mem_of_supported (L-M) P _ z hz
    intro l hl
    simp only [LinearMap.sub_apply,h l hl,sub_self,Submodule.zero_mem]
  simpa only [Submodule.mem_bot,LinearMap.sub_apply,sub_eq_zero] using he

/-- Fallbacks have no effect on subdivision of actual ordered cells. -/
theorem cellBarycentricChainMap_fallback_independent (K : PreAbstractSimplicialComplex V)
    (f₁ f₂ : BarycentricVertex K) (n : ℕ) (z : OrderedListChain V)
    (hz : z∈orderedComplexChains K n) :
    cellBarycentricChainMap K f₁ n z=cellBarycentricChainMap K f₂ n z := by
  classical
  apply orderedListMaps_eq_of_supported _ _ {l | l.length=n ∧ IsOrderedComplexWord K l} z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMaps_eq_of_supported _ _ {w | IsBarycentricWord l.toFinset n w} _
    (barycentricChainWord_supported n l hl.1 hl.2.1)
  intro w hw
  simp only [orderedListChainMap_single]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hvalid : s∈K := by
    rcases hl.2.2 with he | hface
    · have hempty : l.toFinset=∅ := by simp [he]
      have hsub := (hw.2.2 s hs).2
      rw [hempty] at hsub
      have hs0 := Finset.subset_empty.mp hsub
      exact False.elim ((hw.2.2 s hs).1.ne_empty hs0)
    · exact barycentricWord_faces_valid K l.toFinset hface n w hw s hs
  apply Subtype.ext
  rw [faceVertex_val K f₁ s hvalid,faceVertex_val K f₂ s hvalid]

end AsymptoticSierksma
