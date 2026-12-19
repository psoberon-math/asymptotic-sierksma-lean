module
public import AsymptoticSierksma.ZeroFreeComplex

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {A : Type*} [Fintype A]

/-- Vertices of barycentric subdivision are the actual nonempty source faces. -/
abbrev BarycentricVertex (K : PreAbstractSimplicialComplex A) := {s : Finset A // s ∈ K}

/-- The explicit finite chains-of-faces barycentric subdivision. -/
def barycentricSubdivision (K : PreAbstractSimplicialComplex A) :
    AbstractSimplicialComplex (BarycentricVertex K) where
  faces := {t | t.Nonempty ∧ (t : Set (BarycentricVertex K)).Pairwise (fun s u => s.val ⊆ u.val ∨ u.val ⊆ s.val)}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro u hut hu
    exact ⟨hu, ht.2.mono hut⟩
  singleton_mem := by
    intro v
    classical
    exact ⟨Finset.singleton_nonempty _, by simp⟩

/-- Every subdivision simplex has a maximum original face. -/
theorem barycentric_chain_has_max (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    ∃ s ∈ t, ∀ u ∈ t, u.val ⊆ s.val := by
  classical
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image t (fun v => v.val.card) ht.1
  refine ⟨s,hs,?_⟩
  intro u hu
  by_cases he : u = s
  · subst u; exact Finset.Subset.refl _
  · rcases ht.2 hu hs he with hus | hsu
    · exact hus
    · exact (Finset.eq_of_subset_of_card_le hsu (hmax u hu)).ge

/-- Cardinality strictly orders the vertices of an inclusion chain. -/
theorem barycentric_chain_card_injective (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    Set.InjOn (fun v : BarycentricVertex K => v.val.card) (t : Set (BarycentricVertex K)) := by
  intro s hs u hu he
  by_cases hsu : s = u
  · exact hsu
  · rcases ht.2 hs hu hsu with h | h
    · apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le h he.ge
    · apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le h he.le).symm

/-- Barycentric subdivision does not increase simplex dimension. -/
theorem barycentric_chain_card_le (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K)
    (s : BarycentricVertex K) (hmax : ∀ u ∈ t, u.val ⊆ s.val) :
    t.card ≤ s.val.card := by
  classical
  have hi := barycentric_chain_card_injective K t ht
  have hsub : t.image (fun v => v.val.card) ⊆ Finset.Icc 1 s.val.card := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨(K.isRelLowerSet_faces u.property).1.card_pos,
      Finset.card_le_card (hmax u hu)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hcard
  simpa using hcard

/-- The barycenter of an original face, in actual original barycentric coordinates. -/
def barycentricVertex (K : PreAbstractSimplicialComplex A) (s : BarycentricVertex K) :
    RealSimplex A := by
  classical
  refine ⟨fun a => if a ∈ s.val then 1 / (s.val.card : ℝ) else 0, ?_, ?_⟩
  · intro a
    change 0 ≤ if a ∈ s.val then 1 / (s.val.card : ℝ) else 0
    split_ifs <;> positivity
  · have hn : (s.val.card : ℝ) ≠ 0 := by
      exact_mod_cast (K.isRelLowerSet_faces s.property).1.card_ne_zero
    simp [Finset.sum_ite_mem, nsmul_eq_mul, hn]

@[simp]
theorem barycentricVertex_outside (K : PreAbstractSimplicialComplex A)
    (s : BarycentricVertex K) (a : A) (ha : a ∉ s.val) :
    (barycentricVertex K s).val a = 0 := by
  classical
  simp [barycentricVertex, ha]

/-- Coordinates of a barycenter are positive exactly at the vertices of its face. -/
theorem barycentricVertex_pos_iff (K : PreAbstractSimplicialComplex A)
    (s : BarycentricVertex K) (a : A) :
    0 < (barycentricVertex K s).val a ↔ a ∈ s.val := by
  classical
  have hn : (0 : ℝ) < s.val.card := by
    exact_mod_cast (K.isRelLowerSet_faces s.property).1.card_pos
  change (0 < if a ∈ s.val then 1 / (s.val.card : ℝ) else 0) ↔ a ∈ s.val
  by_cases ha : a ∈ s.val <;> simp [ha, hn]

end AsymptoticSierksma
