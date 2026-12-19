module
public import AsymptoticSierksma.BarycentricIteration
public import AsymptoticSierksma.EquivariantChoice
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Equivariant actual barycentric refinement

Group actions lift to the genuine chains-of-faces subdivisions, and the
centroid point maps remain equivariant. The underlying geometric sequence
is exactly the sequence whose mesh bounds were proved in BarycentricIteration.
Freeness on nonempty faces persists and supplies equivariant carrier selectors.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
namespace AsymptoticSierksma
universe u v w
variable {G : Type u} [Group G] {A : Type v} [DecidableEq A] [MulAction G A]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- Averaging commutes with a linear group action and permutation of vertices. -/
theorem faceAverage_smul (s : Finset A) (v : A → E)
    (hv : ∀ (g : G) (x : A), v (g • x)=g • v x) (g : G) :
    faceAverage (g • s) v=g • faceAverage s v := by
  unfold faceAverage
  rw [Finset.card_smul_finset,Finset.smul_finset_def,Finset.sum_image]
  · simp_rw [hv]
    rw [←Finset.smul_sum]
    exact (smul_comm g ((s.card:ℝ)⁻¹) _).symm
  · intro x hx y hy hxy
    exact MulAction.injective g hxy

/-- The face action on vertices of barycentric subdivision. -/
@[instance_reducible]
def barycentricVertexMulAction (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) : MulAction G (BarycentricVertex K) where
  smul g s := ⟨g • s.val,hK g s.val s.property⟩
  one_smul s := Subtype.ext (one_smul G s.val)
  mul_smul g h s := Subtype.ext (mul_smul g h s.val)

/-- Inclusion chains are preserved by the induced action on face vertices. -/
theorem barycentricSubdivision_smul (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) :
    letI := barycentricVertexMulAction K hK
    ∀ g : G, ∀ t ∈ barycentricSubdivision K, g • t∈barycentricSubdivision K := by
  letI := barycentricVertexMulAction K hK
  intro g t ht
  refine ⟨Finset.smul_finset_nonempty.mpr ht.1,?_⟩
  intro s hs r hr hsr
  obtain ⟨s0,hs0,hes⟩ := Finset.mem_smul_finset.mp hs
  obtain ⟨r0,hr0,her⟩ := Finset.mem_smul_finset.mp hr
  subst s
  subst r
  have hne : s0≠r0 := fun h => hsr (congrArg (g • ·) h)
  change (g • s0.val⊆g • r0.val) ∨ (g • r0.val⊆g • s0.val)
  rcases ht.2 hs0 hr0 hne with h | h
  · exact Or.inl (Finset.smul_finset_subset_smul_finset_iff.mpr h)
  · exact Or.inr (Finset.smul_finset_subset_smul_finset_iff.mpr h)

/-- The actual centroid point map of subdivision is equivariant. -/
theorem subdivisionPoint_smul (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) (v : A → E)
    (hv : ∀ (g : G) (x : A), v (g • x)=g • v x) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : G) (s : BarycentricVertex K), subdivisionPoint K v (g • s)=g • subdivisionPoint K v s := by
  letI := barycentricVertexMulAction K hK
  intro g s
  exact faceAverage_smul s.val v hv g

/-- Freeness on original nonempty faces implies freeness on subdivision faces. -/
theorem barycentricSubdivision_face_free [Fintype A] (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K)
    (hfree : ∀ (g : G) (s : Finset A), s∈K → g • s=s → g=1) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : G) (t : Finset (BarycentricVertex K)), t∈barycentricSubdivision K →
      g • t=t → g=1 := by
  letI := barycentricVertexMulAction K hK
  intro g t ht hfix
  obtain ⟨s,hs,hmax⟩ := barycentric_chain_has_max K t ht
  have hgs : g • s∈t := by
    rw [←hfix]
    exact Finset.smul_mem_smul_finset hs
  have hsub := hmax (g • s) hgs
  apply hfree g s.val s.property
  change g • s.val⊆s.val at hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_smul_finset])

/-- Choose an actual vertex in each face, equivariantly, from a free face action.
No ordering or distinguished-position hypothesis is used. -/
theorem exists_equivariant_face_selector (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K)
    (hfree : ∀ (g : G) (s : Finset A), s∈K → g • s=s → g=1) :
    letI := barycentricVertexMulAction K hK
    ∃ L : BarycentricVertex K → A,
      (∀ s, L s∈s.val) ∧ ∀ (g : G) (s : BarycentricVertex K), L (g • s)=g • L s := by
  letI := barycentricVertexMulAction K hK
  apply exists_equivariant_choice (G:=G)
    (fun g s hs => hfree g s.val s.property (congrArg Subtype.val hs))
    (fun s : BarycentricVertex K => (s.val : Set A))
  · intro s
    exact (K.isRelLowerSet_faces s.property).1
  · intro g s a ha
    exact Finset.smul_mem_smul_finset ha

/-- A finite geometric complex with an actual compatible group action. -/
structure EquivariantGeometricComplex (G : Type u) [Group G]
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] where
  geometry : FiniteGeometricComplex.{v,w} E
  [decidableVertex : DecidableEq geometry.Vertex]
  [vertexAction : MulAction G geometry.Vertex]
  face_stable : ∀ g : G, ∀ s ∈ geometry.complex, g • s∈geometry.complex
  point_smul : ∀ (g : G) (x : geometry.Vertex), geometry.point (g • x)=g • geometry.point x

attribute [instance] EquivariantGeometricComplex.decidableVertex
attribute [instance] EquivariantGeometricComplex.vertexAction

namespace EquivariantGeometricComplex

/-- The lifted group action on a genuine subdivision. -/
def subdivide (K : EquivariantGeometricComplex G E) : EquivariantGeometricComplex G E where
  geometry := K.geometry.subdivide
  decidableVertex := (inferInstance : DecidableEq (BarycentricVertex K.geometry.complex))
  vertexAction := barycentricVertexMulAction K.geometry.complex K.face_stable
  face_stable := by
    intro g s hs
    convert barycentricSubdivision_smul K.geometry.complex K.face_stable g s hs using 1 <;> rfl
  point_smul := by
    intro g s
    exact subdivisionPoint_smul K.geometry.complex K.face_stable K.geometry.point K.point_smul g s

/-- Repeated equivariant barycentric subdivision. -/
def iterate (K : EquivariantGeometricComplex G E) : ℕ → EquivariantGeometricComplex G E
  | 0 => K
  | r+1 => (iterate K r).subdivide

/-- Forgetting the actions gives exactly the previously certified geometric iteration. -/
theorem iterate_geometry (K : EquivariantGeometricComplex G E) (r : ℕ) :
    (K.iterate r).geometry=K.geometry.iterate r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (K.iterate r).geometry.subdivide=(K.geometry.iterate r).subdivide
    rw [ih]

/-- Every actual iterated point map remains equivariant. -/
theorem iterate_point_smul (K : EquivariantGeometricComplex G E) (r : ℕ)
    (g : G) (x : (K.iterate r).geometry.Vertex) :
    (K.iterate r).geometry.point (g • x)=g • (K.iterate r).geometry.point x :=
  (K.iterate r).point_smul g x

/-- Freeness on actual geometric points implies freeness of vertex labels. -/
theorem vertex_action_free_of_point_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (x : K.geometry.Vertex),
      g • K.geometry.point x=K.geometry.point x → g=1) :
    ∀ (g : G) (x : K.geometry.Vertex), g • x=x → g=1 := by
  intro g x hx
  apply hfree g x
  rw [←K.point_smul,hx]

/-- Face freeness persists through every actual equivariant refinement. -/
theorem iterate_face_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (s : Finset K.geometry.Vertex),
      s∈K.geometry.complex → g • s=s → g=1) :
    ∀ r, ∀ (g : G) (s : Finset (K.iterate r).geometry.Vertex),
      s∈(K.iterate r).geometry.complex → g • s=s → g=1 := by
  intro r
  induction r with
  | zero => exact hfree
  | succ r ih =>
    intro g s hs he
    exact barycentricSubdivision_face_free (K.iterate r).geometry.complex
      (K.iterate r).face_stable ih g s hs he

/-- Every stage has an equivariant carrier vertex selector for its next subdivision. -/
theorem iterate_face_selector (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (s : Finset K.geometry.Vertex),
      s∈K.geometry.complex → g • s=s → g=1) (r : ℕ) :
    letI := barycentricVertexMulAction (K.iterate r).geometry.complex (K.iterate r).face_stable
    ∃ L : BarycentricVertex (K.iterate r).geometry.complex → (K.iterate r).geometry.Vertex,
      (∀ s, L s∈s.val) ∧ ∀ (g : G) (s : BarycentricVertex (K.iterate r).geometry.complex),
        L (g • s)=g • L s :=
  exists_equivariant_face_selector (K.iterate r).geometry.complex
    (K.iterate r).face_stable (K.iterate_face_free hfree r)

end EquivariantGeometricComplex
end AsymptoticSierksma
