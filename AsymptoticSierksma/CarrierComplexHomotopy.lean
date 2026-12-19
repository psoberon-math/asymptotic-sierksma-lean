module
public import AsymptoticSierksma.CarrierHomotopy
public import AsymptoticSierksma.BarycentricCellChains
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Equivariance of the actual cone homotopy only needs equivariance of
its chain map on genuine ordered complex cells. The recursive inputs are
boundaries, so no compatibility on arbitrary invalid faces is assumed. -/
theorem carrierHomotopy_natural_on_complex {V W : Type*} [Fintype V]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W)
    (a : List V → V) (b : List W → W) (f : V → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (hab : ∀l,IsOrderedComplexWord K l → l≠[]→f (a l)=b (l.map f))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    orderedListChainMap f (carrierHomotopy A a n z) =
      carrierHomotopy B b n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ IsOrderedComplexWord K l) :
        ((orderedListChainMap f).comp (carrierHomotopy A a (n+1))) (Finsupp.single l 1) =
          ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedComplexChains K n := by
        have hs := orderedComplexChains_boundary K n (Finsupp.single l 1)
          (Finsupp.single_mem_supported ℤ 1 hl)
        simpa only [orderedListBoundary_single,one_smul] using hs
      have hlne : l≠[] := by intro he; simp [he] at hl
      simp only [LinearMap.comp_apply,carrierHomotopy_succ_single,orderedListChainMap_single]
      have hAs := hA (n+1) (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 hl)
      simp only [orderedListChainMap_cone,map_sub,hAs,
        orderedListChainMap_single,ih _ hb,orderedListChainMap_boundaryWord,hab l hl.2 hlne]
    have he := orderedListMap_eq_of_supported
      ((orderedListChainMap f).comp (carrierHomotopy A a (n+1)))
      ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) _ z hz hw
    simpa only [LinearMap.comp_apply] using he

/-- First-vertex contraction commutes with a vertex action on every valid
cell, without an equivariant default vertex or assumptions on invalid lists. -/
theorem firstVertexHomotopy_natural_on_complex {V W : Type*} [Fintype V]
    [Inhabited V] [Inhabited W] (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W) (f : V → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    orderedListChainMap f (carrierHomotopy A firstListAnchor n z) =
      carrierHomotopy B firstListAnchor n (orderedListChainMap f z) :=
  carrierHomotopy_natural_on_complex K A B firstListAnchor firstListAnchor f hA
    (fun l _ hl=>firstListAnchor_natural f l hl) n z hz

/-- The explicit primitive correction for any augmented degreewise chain
map homotopic to identity. This applies once to a whole finite subdivision
iterate; no inverse subdivision or normalization of degenerate lists is used. -/
def carrierDescendedPrimitive {V W M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] M :=
  ψ.comp (S n) - u.comp (carrierHomotopy A anchor n)

/-- An actual primitive after subdivision descends to the original chains.
Closure is stated on all list chains, allowing homotopies with repeated
vertices; the primitive assumption is required only at the chosen input. -/
theorem carrierHomotopy_primitive_descent {V W M : Type*} [AddCommGroup M] [Module ℤ M]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hS : ∀n z,orderedListBoundary W (S (n+1) z)=S n (orderedListBoundary V z))
    (n : ℕ) (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (hclosed : ∀y,u (orderedListBoundary V y)=0)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V (n+1) Set.univ)
    (hprimitive : u (A (n+1) z)=ψ (orderedListBoundary W (S (n+1) z))) :
    u z = carrierDescendedPrimitive A anchor S u ψ n (orderedListBoundary V z) := by
  have hh := congrArg u (carrierHomotopy_identity A anchor hA haug (n+1) z hz)
  simp only [Nat.add_sub_cancel,map_add,map_sub,hclosed,zero_add,hprimitive,hS] at hh
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [hh]
  abel

/-- The same descent theorem directly on genuine ordered cells. -/
theorem carrierHomotopy_primitive_descent_on_complex {V W M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℤ M] (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (hS : ∀n z,orderedListBoundary W (S (n+1) z)=S n (orderedListBoundary V z))
    (n : ℕ) (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (hclosed : ∀y,u (orderedListBoundary V y)=0)
    (z : OrderedListChain V) (hz : z∈orderedComplexChains K (n+1))
    (hprimitive : u (A (n+1) z)=ψ (orderedListBoundary W (S (n+1) z))) :
    u z = carrierDescendedPrimitive A anchor S u ψ n (orderedListBoundary V z) := by
  apply carrierHomotopy_primitive_descent A anchor hA haug S hS n u ψ hclosed z ?_ hprimitive
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) (show
    {l : List V | l.length=n+1 ∧ IsOrderedComplexWord K l} ⊆
    {l : List V | l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)} from by
      intro l hl
      exact ⟨hl.1,by simp⟩)) hz

/-- The descended primitive is itself invariant on genuine ordered cells.
Thus descent produces a quotient cochain, rather than merely a primitive
on the unquotiented complex. -/
theorem carrierDescendedPrimitive_invariant_on_complex {V W M : Type*}
    [Fintype V] [Inhabited V] [AddCommGroup M] [Module ℤ M]
    (K : PreAbstractSimplicialComplex V)
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (S : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (u : OrderedListChain V →ₗ[ℤ] M) (ψ : OrderedListChain W →ₗ[ℤ] M)
    (f : V → V) (g : W → W)
    (hA : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap f (A n z)=A n (orderedListChainMap f z))
    (hS : ∀n z,z∈orderedComplexChains K n →
      orderedListChainMap g (S n z)=S n (orderedListChainMap f z))
    (hu : ∀z,u (orderedListChainMap f z)=u z)
    (hψ : ∀z,ψ (orderedListChainMap g z)=ψ z)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedComplexChains K n) :
    carrierDescendedPrimitive A firstListAnchor S u ψ n (orderedListChainMap f z) =
      carrierDescendedPrimitive A firstListAnchor S u ψ n z := by
  simp only [carrierDescendedPrimitive,LinearMap.sub_apply,LinearMap.comp_apply]
  rw [← hS n z hz,hψ,← firstVertexHomotopy_natural_on_complex K A A f hA n z hz,hu]

end AsymptoticSierksma
