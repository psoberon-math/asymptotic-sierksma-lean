module
public import AsymptoticSierksma.OrderedListChains
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Integral list chains of exact length whose vertices lie in a fixed carrier. -/
def orderedListSupported (V : Type*) (n : ℕ) (S : Set V) : Submodule ℤ (OrderedListChain V) :=
  Finsupp.supported ℤ ℤ {l | l.length=n ∧ ∀ v∈l, v∈S}

/-- Checking the generators in the actual support suffices for any linear map. -/
theorem orderedListMap_mem_of_supported {V W : Type*}
    (L : OrderedListChain V →ₗ[ℤ] OrderedListChain W)
    (P : Set (List V)) (U : Submodule ℤ (OrderedListChain W))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (hword : ∀ l∈P, L (Finsupp.single l 1)∈U) : L z∈U := by
  classical
  have he : z=∑ l∈z.support, z l • Finsupp.single l 1 := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single z).symm
  rw [he,map_sum]
  apply U.sum_mem
  intro l hl
  rw [map_smul]
  exact U.smul_mem _ (hword l ((Finsupp.mem_supported ℤ z).mp hz hl))

/-- Cone support is the image of the old support under cons. -/
theorem orderedListCone_supported {V : Type*} (v : V) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P) :
    orderedListCone v z∈Finsupp.supported ℤ ℤ (List.cons v '' P) := by
  apply orderedListMap_mem_of_supported (orderedListCone v) P _ z hz
  intro l hl
  rw [orderedListCone_single]
  exact Finsupp.single_mem_supported ℤ 1 ⟨l,hl,rfl⟩

/-- Every boundary word is an actual one-vertex deletion in length and carrier. -/
theorem orderedListBoundaryWord_supported {V : Type*} (l : List V) :
    orderedListBoundaryWord l∈Finsupp.supported ℤ ℤ
      {m : List V | m.length+1=l.length ∧ ∀ v∈m, v∈l} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons v l ih =>
    rw [orderedListBoundaryWord]
    apply Submodule.sub_mem
    · apply Finsupp.single_mem_supported
      exact ⟨rfl,fun x hx => List.mem_cons_of_mem v hx⟩
    · have hcone := orderedListCone_supported v _ _ ih
      apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
      rintro m ⟨s,hs,rfl⟩
      refine ⟨by have hh := hs.1; simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (hs.2 x hx)

/-- Boundary lowers exact list length by one and preserves the vertex carrier. -/
theorem orderedListBoundary_supported {V : Type*} (n : ℕ) (S : Set V)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V (n+1) S) :
    orderedListBoundary V z∈orderedListSupported V n S := by
  apply orderedListMap_mem_of_supported (orderedListBoundary V)
    {l | l.length=n+1 ∧ ∀ v∈l,v∈S} _ z hz
  intro l hl
  rw [orderedListBoundary_single,one_smul]
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_)
    (orderedListBoundaryWord_supported l)
  intro m hm
  exact ⟨by have hh := hm.1; have hh' := hl.1; omega,fun v hv => hl.2 v (hm.2 v hv)⟩

/-- Coning raises exact list length and adjoins only its apex to the carrier. -/
theorem orderedListCone_length_carrier {V : Type*} (v : V) (n : ℕ) (S : Set V)
    (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    orderedListCone v z∈orderedListSupported V (n+1) (insert v S) := by
  have hcone := orderedListCone_supported v _ z hz
  apply (Finsupp.supported_mono (M:=ℤ) (R:=ℤ) ?_) hcone
  rintro m ⟨l,hl,rfl⟩
  refine ⟨by simp [hl.1],?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (hl.2 x hx)

/-- If the apex is already allowed, coning preserves that same carrier. -/
theorem orderedListCone_length_supported {V : Type*} (v : V) (n : ℕ) (S : Set V)
    (hv : v∈S) (z : OrderedListChain V) (hz : z∈orderedListSupported V n S) :
    orderedListCone v z∈orderedListSupported V (n+1) S := by
  simpa only [Set.insert_eq_of_mem hv] using orderedListCone_length_carrier v n S z hz

end AsymptoticSierksma
