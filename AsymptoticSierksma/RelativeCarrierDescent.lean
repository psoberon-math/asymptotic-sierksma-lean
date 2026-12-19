module
public import AsymptoticSierksma.CarrierComplexHomotopy
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The actual cone homotopy preserves a side carrier when its map does so
on genuine source cells. Its own repeated-vertex outputs cause no additional
hypothesis: recursion only uses boundaries of the original genuine cells. -/
theorem carrierHomotopy_supported_on_complex {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ→OrderedListChain V→ₗ[ℤ]OrderedListChain V) (anchor : List V→V)
    (hanchor : ∀l,l≠[]→anchor l∈l) (B : Set V)
    (hA : ∀n z,z∈orderedComplexChains K n →z∈orderedListSupported V n B →
      A n z∈orderedListSupported V n B)
    (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    carrierHomotopy A anchor n z∈orderedListSupported V (n+1) B := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hz : z∈Finsupp.supported ℤ ℤ
        {l : List V | l.length=n+1 ∧ IsOrderedComplexWord K l ∧ ∀v∈l,v∈B} := by
      rw [Finsupp.mem_supported] at *
      intro l hl
      exact ⟨(hzK hl).1,(hzK hl).2,(hzB hl).2⟩
    apply orderedListMap_mem_of_supported (carrierHomotopy A anchor (n+1)) _ _ z hz
    intro l hl
    rw [carrierHomotopy_succ_single]
    have hne : l≠[] := by intro he;simp [he] at hl
    have hlK : Finsupp.single l (1:ℤ)∈orderedComplexChains K (n+1) :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl.1,hl.2.1⟩
    have hlB : Finsupp.single l (1:ℤ)∈orderedListSupported V (n+1) B :=
      Finsupp.single_mem_supported ℤ 1 ⟨hl.1,hl.2.2⟩
    apply orderedListCone_length_supported _ (n+1) B (hl.2.2 _ (hanchor l hne))
    apply Submodule.sub_mem
    · exact Submodule.sub_mem _ (hA _ _ hlK hlB) hlB
    · apply ih
      · simpa only [orderedListBoundary_single,one_smul] using
          orderedComplexChains_boundary K n (Finsupp.single l 1) hlK
      · simpa only [orderedListBoundary_single,one_smul] using
          orderedListBoundary_supported n B (Finsupp.single l 1) hlB

/-- Relative descent keeps a primitive zero on each chosen boundary side.
All maps here are the explicit carrier-homotopy maps, not inverse-subdivision
axioms. The same theorem applies separately to each coordinate side. -/
theorem carrierDescendedPrimitive_zero_on_side {V W M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ→OrderedListChain V→ₗ[ℤ]OrderedListChain V) (anchor : List V→V)
    (hanchor : ∀l,l≠[]→anchor l∈l)
    (S : ℕ→OrderedListChain V→ₗ[ℤ]OrderedListChain W)
    (B : Set V) (B' : Set W)
    (hA : ∀n z,z∈orderedComplexChains K n →z∈orderedListSupported V n B →
      A n z∈orderedListSupported V n B)
    (hS : ∀n z,z∈orderedComplexChains K n →z∈orderedListSupported V n B →
      S n z∈orderedListSupported W n B')
    (u : OrderedListChain V→ₗ[ℤ]M) (ψ : OrderedListChain W→ₗ[ℤ]M) (n : ℕ)
    (hu : ∀z,z∈orderedListSupported V (n+1) B →u z=0)
    (hψ : ∀z,z∈orderedListSupported W n B' →ψ z=0)
    (z : OrderedListChain V) (hzK : z∈orderedComplexChains K n)
    (hzB : z∈orderedListSupported V n B) :
    carrierDescendedPrimitive A anchor S u ψ n z=0 := by
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [hψ _ (hS n z hzK hzB),hu _
    (carrierHomotopy_supported_on_complex K A anchor hanchor B hA n z hzK hzB),sub_self]

/-- A barycentric vertex lies on a side exactly when every vertex of its
actual carrier face lies on that side. -/
def barycentricSideCarrier {V : Type*} (K : PreAbstractSimplicialComplex V)
    (B : Set V) : Set (BarycentricVertex K) := {s | ∀v∈s.val,v∈B}

/-- Genuine signed subdivision preserves each individual side carrier;
no unsupported assumption about the fallback vertex is needed. -/
theorem cellBarycentricChainMap_side_supported {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (B : Set V) (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    cellBarycentricChainMap K fallback n z∈orderedListSupported (BarycentricVertex K) n
      (barycentricSideCarrier K B) := by
  classical
  have hz : z∈Finsupp.supported ℤ ℤ
      {l : List V | l.length=n ∧ IsOrderedComplexWord K l ∧ ∀v∈l,v∈B} := by
    rw [Finsupp.mem_supported] at *
    intro l hl
    exact ⟨(hzK hl).1,(hzK hl).2,(hzB hl).2⟩
  apply orderedListMap_mem_of_supported (cellBarycentricChainMap K fallback n) _ _ z hz
  intro l hl
  simp only [cellBarycentricChainMap,LinearMap.comp_apply,barycentricChainMap_single,one_smul]
  apply orderedListMap_mem_of_supported (orderedListChainMap (faceVertex K fallback))
    {w | IsBarycentricWord l.toFinset n w} _ _
    (barycentricChainWord_supported n l hl.1 hl.2.1.1)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro s hs v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have htK : t∈K := by
    rcases hl.2.1.2 with he | hf
    · exfalso
      obtain ⟨x,hx⟩ := (hw.2.2 t ht).1
      have hx' := (hw.2.2 t ht).2 hx
      simpa [he] using hx'
    · exact barycentricWord_faces_valid K l.toFinset hf n w hw t ht
  rw [faceVertex_val K fallback t htK] at hv
  exact hl.2.2 v (List.mem_toFinset.mp ((hw.2.2 t ht).2 hv))

/-- Any actual carrier vertex selector maps a refined side back into the
same original side, hence supports the relative carrier-homotopy correction. -/
theorem cellBarycentricLastVertex_side_supported {V : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (L : BarycentricVertex K→V) (hL : ∀s,L s∈s.val)
    (B : Set V) (n : ℕ) (z : OrderedListChain V)
    (hzK : z∈orderedComplexChains K n) (hzB : z∈orderedListSupported V n B) :
    orderedListChainMap L (cellBarycentricChainMap K fallback n z)∈orderedListSupported V n B := by
  apply orderedListMap_mem_of_supported (orderedListChainMap L)
    {w : List (BarycentricVertex K) | w.length=n ∧ ∀s∈w,s∈barycentricSideCarrier K B} _ _
    (cellBarycentricChainMap_side_supported K fallback B n z hzK hzB)
  intro w hw
  rw [orderedListChainMap_single]
  apply Finsupp.single_mem_supported
  refine ⟨by simpa using hw.1,?_⟩
  intro v hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  exact hw.2 s hs (L s) (hL s)

/-- The actual one-step barycentric descent preserves zero on any original
side, using a carrier selector. Iterating this statement keeps all cube sides
relative simultaneously, without an assumed inverse to subdivision. -/
theorem cellBarycentricDescendedPrimitive_zero_on_side {V M : Type*}
    [Fintype V] [Inhabited V] [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V) (fallback : BarycentricVertex K)
    (L : BarycentricVertex K→V) (hL : ∀s,L s∈s.val)
    (B : Set V) (u : OrderedListChain V→ₗ[ℤ]M)
    (ψ : OrderedListChain (BarycentricVertex K)→ₗ[ℤ]M) (n : ℕ)
    (hu : ∀z,z∈orderedListSupported V (n+1) B →u z=0)
    (hψ : ∀z,z∈orderedListSupported (BarycentricVertex K) n (barycentricSideCarrier K B) →ψ z=0)
    (z : OrderedListChain V) (hzK : z∈orderedComplexChains K n)
    (hzB : z∈orderedListSupported V n B) :
    carrierDescendedPrimitive
      (fun q=>(orderedListChainMap L).comp (cellBarycentricChainMap K fallback q))
      firstListAnchor (cellBarycentricChainMap K fallback) u ψ n z=0 := by
  exact carrierDescendedPrimitive_zero_on_side K
    (fun q=>(orderedListChainMap L).comp (cellBarycentricChainMap K fallback q))
    firstListAnchor firstListAnchor_mem (cellBarycentricChainMap K fallback) B (barycentricSideCarrier K B)
    (fun q w hwK hwB=>cellBarycentricLastVertex_side_supported K fallback L hL B q w hwK hwB)
    (fun q w hwK hwB=>cellBarycentricChainMap_side_supported K fallback B q w hwK hwB)
    u ψ n hu hψ z hzK hzB

end AsymptoticSierksma
