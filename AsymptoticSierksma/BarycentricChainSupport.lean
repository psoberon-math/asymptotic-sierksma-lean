module
public import AsymptoticSierksma.BarycentricChains
public import AsymptoticSierksma.OrderedListChainSupport

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Each boundary term is literally a one-vertex sublist, not merely an
arbitrary list with the same vertex carrier. -/
theorem orderedListBoundaryWord_sublist {V : Type*} (l : List V) :
    orderedListBoundaryWord l ∈ Finsupp.supported ℤ ℤ
      {m : List V | m.length+1=l.length ∧ m.Sublist l} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons v l ih =>
    rw [orderedListBoundaryWord]
    apply Submodule.sub_mem
    · exact Finsupp.single_mem_supported ℤ 1 ⟨rfl,List.sublist_cons_self v l⟩
    · have hcone := orderedListCone_supported v _ _ ih
      apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
      rintro m ⟨s,hs,rfl⟩
      exact ⟨by have hh := hs.1; simp only [List.length_cons]; omega, hs.2.cons₂ v⟩

/-- Subdivision uses decreasing nonempty chains of actual subfaces. -/
def IsBarycentricWord {V : Type*} (S : Finset V) (n : ℕ) (w : List (Finset V)) : Prop :=
  w.length=n ∧ w.Pairwise (fun s t => t ⊂ s) ∧ ∀ s∈w, s.Nonempty ∧ s ⊆ S

/-- Every term of the actual signed subdivision is a genuine barycentric
simplex inside the original face, with exactly the original vertex count. -/
theorem barycentricChainWord_supported {V : Type*} [DecidableEq V]
    (n : ℕ) (l : List V) (hlen : l.length=n) (hnd : l.Nodup) :
    barycentricChainWord n l ∈ Finsupp.supported ℤ ℤ
      {w | IsBarycentricWord l.toFinset n w} := by
  induction n generalizing l with
  | zero =>
    exact Finsupp.single_mem_supported ℤ 1 (by simp [IsBarycentricWord])
  | succ n ih =>
    rw [barycentricChainWord_succ]
    change ((orderedListCone l.toFinset).comp (barycentricChainMap V n))
      (orderedListBoundaryWord l) ∈ _
    apply orderedListMap_mem_of_supported _
      {m : List V | m.length+1=l.length ∧ m.Sublist l} _ _
      (orderedListBoundaryWord_sublist l)
    intro m hm
    have hmn : m.length=n := by have hh := hm.1; omega
    have hmnd : m.Nodup := hm.2.nodup hnd
    have hmSub : m.toFinset ⊆ l.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hm.2.subset (List.mem_toFinset.mp hx))
    have hmProper : m.toFinset ⊂ l.toFinset := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hmSub, ?_⟩
      intro he
      have hc := congrArg Finset.card he
      rw [List.toFinset_card_of_nodup hmnd, List.toFinset_card_of_nodup hnd] at hc
      omega
    simp only [LinearMap.comp_apply, barycentricChainMap_single, one_smul]
    have hcone := orderedListCone_supported l.toFinset _ _ (ih m hmn hmnd)
    apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
    rintro w ⟨t,ht,rfl⟩
    refine ⟨by simp [ht.1], List.pairwise_cons.mpr ⟨?_,ht.2.1⟩, ?_⟩
    · intro s hs
      exact Finset.ssubset_of_subset_of_ssubset (ht.2.2 s hs).2 hmProper
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨?_,Finset.Subset.refl _⟩
        have hc : 0 < l.toFinset.card := by rw [List.toFinset_card_of_nodup hnd,hlen]; omega
        exact Finset.card_pos.mp hc
      · exact ⟨(ht.2.2 s hs).1, (ht.2.2 s hs).2.trans hmSub⟩

end AsymptoticSierksma
