module
public import AsymptoticSierksma.BarycentricIteration
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The actual cone on the barycentric subdivision of a boundary complex.
`none` is the apex; the other vertices are nonempty original faces. -/
def rankedBarycentricCone {V : Type*} (K : PreAbstractSimplicialComplex V) :
    AbstractSimplicialComplex (Option (BarycentricVertex K)) where
  faces := {s | s.Nonempty ∧ ∀u v, some u∈s → some v∈s → u.val⊆v.val ∨ v.val⊆u.val}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1,fun t hts ht => ⟨ht,fun u v hu hv => hs.2 u v (hts hu) (hts hv)⟩⟩
  singleton_mem := by
    intro v
    classical
    refine ⟨Finset.singleton_nonempty _,?_⟩
    intro a b ha hb
    have hab : a=b := Option.some.inj ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)
    exact Or.inl (hab ▸ Finset.Subset.refl _)

/-- The manuscript's disk rank: zero at the cone apex and the original
face cardinality at each barycentric boundary vertex. -/
def barycentricConeRank {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) : Option (BarycentricVertex K) → Fin (q+1)
  | none => ⟨0,by omega⟩
  | some s => ⟨s.val.card,Nat.lt_succ_of_le (hcard s.val s.property)⟩

@[simp] theorem barycentricConeRank_apex {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) : (barycentricConeRank K q hcard none).val=0 := rfl

@[simp] theorem barycentricConeRank_boundary {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q) (v : BarycentricVertex K) :
    (barycentricConeRank K q hcard (some v)).val=v.val.card := rfl

/-- Distinct vertices of every actual cone face have distinct ranks. -/
theorem barycentricConeRank_injOn {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K) :
    Set.InjOn (barycentricConeRank K q hcard) (t : Set (Option (BarycentricVertex K))) := by
  intro u hu v hv he
  have he' := congrArg Fin.val he
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      have hp := (K.isRelLowerSet_faces v.property).1.card_pos
      simp only [barycentricConeRank] at he'
      omega
  | some u =>
    cases v with
    | none =>
      have hp := (K.isRelLowerSet_faces u.property).1.card_pos
      simp only [barycentricConeRank] at he'
      omega
    | some v =>
      apply congrArg some
      apply Subtype.ext
      change u.val.card=v.val.card at he'
      rcases ht.2 u v hu hv with h | h
      · exact Finset.eq_of_subset_of_card_le h he'.ge
      · exact (Finset.eq_of_subset_of_card_le h he'.le).symm

/-- The actual coned subdivision has dimension at most the disk dimension. -/
theorem rankedBarycentricCone_card_le {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K) :
    t.card≤q+1 := by
  classical
  have h := Finset.card_image_of_injOn (barycentricConeRank_injOn K q hcard t ht)
  have hle := Finset.card_le_univ (t.image (barycentricConeRank K q hcard))
  rw [h,Fintype.card_fin] at hle
  exact hle

/-- Every top disk face is ordered by its ranks `0,...,q`; this is an
actual enumeration of its original vertices and is compatible with subfaces. -/
theorem rankedBarycentricCone_top_order {V : Type*} (K : PreAbstractSimplicialComplex V)
    (q : ℕ) (hcard : ∀s∈K,s.card≤q)
    (t : Finset (Option (BarycentricVertex K))) (ht : t∈rankedBarycentricCone K)
    (hsize : t.card=q+1) :
    ∃ e : Fin (q+1) ≃ t, ∀i,barycentricConeRank K q hcard (e i).val=i := by
  classical
  let f : t → Fin (q+1) := fun v => barycentricConeRank K q hcard v.val
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (barycentricConeRank_injOn K q hcard t ht u.property v.property h)
  have hc : Fintype.card t=Fintype.card (Fin (q+1)) := by simpa using hsize
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  exact ⟨e.symm,fun i => e.apply_symm_apply i⟩

end AsymptoticSierksma
