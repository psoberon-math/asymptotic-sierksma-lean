module
public import AsymptoticSierksma.BarycentricChains
public import AsymptoticSierksma.OrderedListChainSupport
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Equality of linear maps on the actual supported generators extends to
all chains with that support, allowing arbitrary cancellations. -/
theorem orderedListMap_eq_of_supported {V W : Type*}
    (L K : OrderedListChain V →ₗ[ℤ] OrderedListChain W) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (hword : ∀l∈P,L (Finsupp.single l 1)=K (Finsupp.single l 1)) : L z=K z := by
  have h := orderedListMap_mem_of_supported (L-K) P ⊥ z hz (by
    intro l hl
    simpa only [LinearMap.sub_apply,Submodule.mem_bot,sub_eq_zero] using hword l hl)
  simpa only [LinearMap.sub_apply,Submodule.mem_bot,sub_eq_zero] using h

/-- Recursive cone construction of a carrier homotopy; the parameter is
the number of vertices, including the augmented empty generator. -/
def carrierHomotopyWord {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) :
    ℕ → List V → OrderedListChain V
  | 0, _ => 0
  | n+1, l => orderedListCone (anchor l)
      (A (n+1) (Finsupp.single l 1) - Finsupp.single l 1 -
        Finsupp.linearCombination ℤ (carrierHomotopyWord A anchor n) (orderedListBoundaryWord l))

def carrierHomotopy {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) (n : ℕ) :
    OrderedListChain V →ₗ[ℤ] OrderedListChain V :=
  Finsupp.linearCombination ℤ (carrierHomotopyWord A anchor n)

@[simp]
theorem carrierHomotopy_single {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (n : ℕ) (l : List V) (c : ℤ) :
    carrierHomotopy A anchor n (Finsupp.single l c) = c • carrierHomotopyWord A anchor n l := by
  simp [carrierHomotopy]

@[simp]
theorem carrierHomotopy_zero {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V) :
    carrierHomotopy A anchor 0 = 0 := by
  ext l c
  simp [carrierHomotopyWord]

theorem carrierHomotopy_succ_single {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (n : ℕ) (l : List V) :
    carrierHomotopy A anchor (n+1) (Finsupp.single l 1) =
      orderedListCone (anchor l) (A (n+1) (Finsupp.single l 1) - Finsupp.single l 1 -
        carrierHomotopy A anchor n (orderedListBoundaryWord l)) := by
  rw [carrierHomotopy_single,one_smul]
  rfl

/-- The actual chain homotopy identity from an augmented degreewise chain
map to the identity, proved on every chain of the indicated degree. -/
theorem carrierHomotopy_identity {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hA : ∀n z,orderedListBoundary V (A (n+1) z)=A n (orderedListBoundary V z))
    (haug : A 0 (Finsupp.single [] 1)=Finsupp.single [] 1)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListBoundary V (carrierHomotopy A anchor n z) +
      carrierHomotopy A anchor (n-1) (orderedListBoundary V z) = A n z-z := by
  induction n generalizing z with
  | zero =>
    have hw (l : List V) (hl : l.length=0 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListBoundary V).comp (carrierHomotopy A anchor 0) +
          (carrierHomotopy A anchor (0-1)).comp (orderedListBoundary V)) (Finsupp.single l 1) =
        (A 0 - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) (Finsupp.single l 1) := by
      have hl0 : l=[] := List.length_eq_zero_iff.mp hl.1
      subst l
      simp [haug]
    have he := orderedListMap_eq_of_supported
      ((orderedListBoundary V).comp (carrierHomotopy A anchor 0) +
        (carrierHomotopy A anchor (0-1)).comp (orderedListBoundary V))
      (A 0 - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) _ z hz hw
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] using he
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListBoundary V).comp (carrierHomotopy A anchor (n+1)) +
          (carrierHomotopy A anchor ((n+1)-1)).comp (orderedListBoundary V)) (Finsupp.single l 1) =
        (A (n+1) - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedListSupported V n Set.univ := by
        have hs : Finsupp.single l (1:ℤ)∈orderedListSupported V (n+1) Set.univ :=
          Finsupp.single_mem_supported ℤ 1 hl
        simpa only [orderedListBoundary_single,one_smul] using orderedListBoundary_supported n Set.univ _ hs
      have hi := ih (orderedListBoundaryWord l) hb
      simp only [orderedListBoundaryWord_squared,map_zero,add_zero] at hi
      have he : orderedListBoundary V
          (A (n+1) (Finsupp.single l 1)-Finsupp.single l 1-
            carrierHomotopy A anchor n (orderedListBoundaryWord l)) = 0 := by
        rw [map_sub,map_sub,hA,orderedListBoundary_single,one_smul,hi]
        abel
      simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        Nat.add_sub_cancel]
      rw [carrierHomotopy_succ_single,orderedListBoundary_cone,he,map_zero,sub_zero,
        orderedListBoundary_single,one_smul]
      abel
    have he := orderedListMap_eq_of_supported
      ((orderedListBoundary V).comp (carrierHomotopy A anchor (n+1)) +
        (carrierHomotopy A anchor ((n+1)-1)).comp (orderedListBoundary V))
      (A (n+1) - (LinearMap.id : OrderedListChain V →ₗ[ℤ] OrderedListChain V)) _ z hz hw
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] using he

/-- If the chain map preserves a carrier, the recursive homotopy does too.
The apex is chosen from the original nonempty simplex. -/
theorem carrierHomotopy_supported {V : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V) (anchor : List V → V)
    (hanchor : ∀l,l≠[]→anchor l∈l) (S : Set V)
    (hA : ∀n z,z∈orderedListSupported V n S → A n z∈orderedListSupported V n S)
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    carrierHomotopy A anchor n z∈orderedListSupported V (n+1) S := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    apply orderedListMap_mem_of_supported (carrierHomotopy A anchor (n+1)) _ _ z hz
    intro l hl
    rw [carrierHomotopy_succ_single]
    have hlne : l≠[] := by intro he; simp [he] at hl
    apply orderedListCone_length_supported _ (n+1) S (hl.2 _ (hanchor l hlne))
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · exact hA _ _ (Finsupp.single_mem_supported ℤ 1 hl)
      · exact Finsupp.single_mem_supported ℤ 1 hl
    · apply ih
      have hs := orderedListBoundary_supported n S (Finsupp.single l 1)
        (Finsupp.single_mem_supported ℤ 1 hl)
      simpa only [orderedListBoundary_single,one_smul] using hs

/-- The recursive carrier homotopy respects vertex maps whenever the
chain maps do and the nonempty-simplex apex choices agree. -/
theorem carrierHomotopy_natural {V W : Type*}
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W)
    (a : List V → V) (b : List W → W) (f : V → W)
    (hA : ∀n z,z∈orderedListSupported V n Set.univ →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (hab : ∀l,l≠[]→f (a l)=b (l.map f))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListChainMap f (carrierHomotopy A a n z) =
      carrierHomotopy B b n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hw (l : List V) (hl : l.length=n+1 ∧ ∀v∈l,v∈(Set.univ : Set V)) :
        ((orderedListChainMap f).comp (carrierHomotopy A a (n+1))) (Finsupp.single l 1) =
          ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) (Finsupp.single l 1) := by
      have hb : orderedListBoundaryWord l∈orderedListSupported V n Set.univ := by
        have hs := orderedListBoundary_supported n Set.univ (Finsupp.single l 1)
          (Finsupp.single_mem_supported ℤ 1 hl)
        simpa only [orderedListBoundary_single,one_smul] using hs
      have hlne : l≠[] := by intro he; simp [he] at hl
      simp only [LinearMap.comp_apply,carrierHomotopy_succ_single,orderedListChainMap_single]
      have hAs := hA (n+1) (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 hl)
      simp only [orderedListChainMap_cone,map_sub,hAs,
        orderedListChainMap_single,ih _ hb,orderedListChainMap_boundaryWord,hab l hlne]
    have he := orderedListMap_eq_of_supported
      ((orderedListChainMap f).comp (carrierHomotopy A a (n+1)))
      ((carrierHomotopy B b (n+1)).comp (orderedListChainMap f)) _ z hz hw
    simpa only [LinearMap.comp_apply] using he

/-- The first listed original vertex is a carrier-preserving apex. The
arbitrary default is used only for the empty list, where the homotopy is zero. -/
def firstListAnchor {V : Type*} [Inhabited V] (l : List V) : V := l.headD default

theorem firstListAnchor_mem {V : Type*} [Inhabited V] (l : List V) (hl : l≠[]) :
    firstListAnchor l∈l := by
  cases l with
  | nil => contradiction
  | cons v l => simp [firstListAnchor]

/-- In particular, the chosen first-vertex apex is compatible with every
simultaneous color translation, without needing an invariant default vertex. -/
theorem firstListAnchor_natural {V W : Type*} [Inhabited V] [Inhabited W]
    (f : V → W) (l : List V) (hl : l≠[]) :
    f (firstListAnchor l)=firstListAnchor (l.map f) := by
  cases l with
  | nil => contradiction
  | cons v l => rfl

/-- Concrete first-vertex carrier homotopy, equivariant for every vertex
map compatible with the original degreewise chain maps. -/
theorem firstVertexHomotopy_natural {V W : Type*} [Inhabited V] [Inhabited W]
    (A : ℕ → OrderedListChain V →ₗ[ℤ] OrderedListChain V)
    (B : ℕ → OrderedListChain W →ₗ[ℤ] OrderedListChain W) (f : V → W)
    (hA : ∀n z,z∈orderedListSupported V n Set.univ →
      orderedListChainMap f (A n z)=B n (orderedListChainMap f z))
    (n : ℕ) (z : OrderedListChain V) (hz : z∈orderedListSupported V n Set.univ) :
    orderedListChainMap f (carrierHomotopy A firstListAnchor n z) =
      carrierHomotopy B firstListAnchor n (orderedListChainMap f z) :=
  carrierHomotopy_natural A B firstListAnchor firstListAnchor f hA
    (firstListAnchor_natural f) n z hz

end AsymptoticSierksma
