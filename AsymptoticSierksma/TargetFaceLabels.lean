module
public import AsymptoticSierksma.PrimeSourceAction
public import AsymptoticSierksma.FiniteStarApproximation
public import AsymptoticSierksma.EquivariantRefinement
public import AsymptoticSierksma.TargetCarryAntitone
public import AsymptoticSierksma.ListCarryEquivariance
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Every actual target simplex remains proper in each block after color translation. -/
theorem boundaryJoinComplex_smul (B C : Type*) [AddCommGroup C] [DecidableEq B]
    [DecidableEq C] (g : Multiplicative C) (s : Finset (B × C))
    (hs : s ∈ boundaryJoinComplex B C) : g • s ∈ boundaryJoinComplex B C := by
  refine ⟨Finset.smul_finset_nonempty.mpr hs.1, ?_⟩
  intro b
  obtain ⟨c,hc⟩ := hs.2 b
  refine ⟨g.toAdd+c, ?_⟩
  intro hm
  obtain ⟨v,hv,he⟩ := Finset.mem_smul_finset.mp hm
  apply hc
  have hvb : v=(b,c) := by
    apply MulAction.injective g
    simpa only [colorVertex_smul] using he
  simpa only [hvb] using hv

/-- The action on target face vertices is the genuine induced face action. -/
instance primeTargetFaceAction (p : ℕ) (B : Type*) [DecidableEq B] :
    MulAction (Multiplicative (ZMod p)) (BarycentricVertex (boundaryJoinComplex B (ZMod p))) :=
  barycentricVertexMulAction _ (boundaryJoinComplex_smul B (ZMod p))

/-- Actual prime target faces have trivial stabilizers for this action. -/
theorem boundaryJoinComplex_face_free (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B]
    (g : Multiplicative (ZMod p)) (s : Finset (B × ZMod p))
    (hs : s ∈ boundaryJoinComplex B (ZMod p)) (hfix : g • s=s) : g=1 := by
  have hz := prime_target_face_free p B ⟨s,hs⟩ g.toAdd (by
    intro bc hbc
    have hm := Finset.smul_mem_smul_finset (a:=g) hbc
    rw [hfix] at hm
    simpa only [colorVertex_smul,add_comm] using hm)
  exact congrArg Multiplicative.ofAdd hz

/-- A color label on actual target faces, obtained by choosing a contained
vertex equivariantly. No root, cut, or cohomology hypothesis is imposed. -/
theorem exists_prime_target_face_label (p : ℕ) [Fact p.Prime]
    (B : Type*) [Fintype B] [DecidableEq B] :
    ∃ label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p,
      ∀ (g : Multiplicative (ZMod p)) s, label (g • s)=label s+g.toAdd := by
  obtain ⟨L,hL,hLeq⟩ := exists_equivariant_face_selector
    (boundaryJoinComplex B (ZMod p)) (boundaryJoinComplex_smul B (ZMod p))
    (boundaryJoinComplex_face_free p B)
  refine ⟨fun s => (L s).2, ?_⟩
  intro g s
  simpa only [colorVertex_smul,add_comm] using congrArg Prod.snd (hLeq g s)

/-- The barycentric image of a simplicial vertex selector is an actual
nonempty target face, including when several source vertices have one image. -/
def selectorFaceImage {V B C : Type*} [DecidableEq B] [DecidableEq C]
    (K : PreAbstractSimplicialComplex V) (a : V → B × C)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B C) :
    BarycentricVertex K → BarycentricVertex (boundaryJoinComplex B C) :=
  fun s => ⟨s.val.image a,ha s.val s.property⟩

/-- Simplicial image preserves inclusion of faces. -/
theorem selectorFaceImage_mono {V B C : Type*} [DecidableEq B] [DecidableEq C]
    (K : PreAbstractSimplicialComplex V) (a : V → B × C)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B C)
    (s t : BarycentricVertex K) (hst : s.val ⊆ t.val) :
    (selectorFaceImage K a ha s).val ⊆ (selectorFaceImage K a ha t).val :=
  Finset.image_subset_image hst

/-- A full descending source face chain has zero target carry coefficient,
using only the proven target cardinal bound. -/
theorem selectorFaceImage_carry_zero {V B : Type*} [DecidableEq B] [Fintype B]
    (p k : ℕ) [NeZero p] (hdim : 2*k=Fintype.card B*(p-1))
    (K : PreAbstractSimplicialComplex V) (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (s : Fin (2*k+1) → BarycentricVertex K) (hs : Antitone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (selectorFaceImage K a ha (s i))) = 0 := by
  exact prime_target_antitone_chain_carry_eq_zero p k B hdim label
    (fun i => selectorFaceImage K a ha (s i))
    (fun i j hij => selectorFaceImage_mono K a ha _ _ (hs hij))

/-- Equivariance of the actual barycentric image map. -/
theorem selectorFaceImage_equivariant {V B : Type*} [DecidableEq V] [DecidableEq B]
    (p : ℕ) [MulAction (Multiplicative (ZMod p)) V]
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ g : Multiplicative (ZMod p), ∀ s ∈ K, g • s ∈ K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (haeq : ∀ (g : Multiplicative (ZMod p)) v, a (g • v)=g • a v) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : Multiplicative (ZMod p)) s,
      selectorFaceImage K a ha (g • s)=g • selectorFaceImage K a ha s := by
  letI := barycentricVertexMulAction K hK
  intro g s
  apply Subtype.ext
  change (g • s.val).image a = g • (s.val.image a)
  simp only [Finset.smul_finset_def,Finset.image_image]
  congr 1
  funext v
  exact haeq g v

/-- The pulled-back target label is an actual equivariant source face label. -/
theorem selectorFaceLabel_equivariant {V B : Type*} [DecidableEq V] [DecidableEq B]
    (p : ℕ) [MulAction (Multiplicative (ZMod p)) V]
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀ g : Multiplicative (ZMod p), ∀ s ∈ K, g • s ∈ K)
    (a : V → B × ZMod p)
    (ha : ∀ s ∈ K, s.image a ∈ boundaryJoinComplex B (ZMod p))
    (haeq : ∀ (g : Multiplicative (ZMod p)) v, a (g • v)=g • a v)
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod p)) → ZMod p)
    (heq : ∀ (g : Multiplicative (ZMod p)) s, label (g • s)=label s+g.toAdd) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : Multiplicative (ZMod p)) s,
      label (selectorFaceImage K a ha (g • s))=label (selectorFaceImage K a ha s)+g.toAdd := by
  letI := barycentricVertexMulAction K hK
  intro g s
  rw [selectorFaceImage_equivariant p K hK a ha haeq,heq]

end AsymptoticSierksma
