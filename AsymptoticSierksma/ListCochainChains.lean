module
public import AsymptoticSierksma.ListCarryEquivariance
public import AsymptoticSierksma.OrderedListChainSupport
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A scalar linear map vanishes on a supported chain once it vanishes on
every supported unit generator. -/
theorem listChainMap_zero_of_supported {V M : Type*} [AddCommGroup M]
    (L : OrderedListChain V →ₗ[ℤ] M) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P, L (Finsupp.single l 1)=0) : L z=0 := by
  classical
  have he : z=∑ l∈z.support, z l • Finsupp.single l 1 := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single z).symm
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro l hl
  rw [map_smul,h l ((Finsupp.mem_supported ℤ z).mp hz hl),smul_zero]

/-- Equality of scalar maps on all generators in the actual support. -/
theorem listChainMaps_eq_of_supported {V M : Type*} [AddCommGroup M]
    (L R : OrderedListChain V →ₗ[ℤ] M) (P : Set (List V))
    (z : OrderedListChain V) (hz : z∈Finsupp.supported ℤ ℤ P)
    (h : ∀ l∈P, L (Finsupp.single l 1)=R (Finsupp.single l 1)) : L z=R z := by
  apply sub_eq_zero.mp
  exact listChainMap_zero_of_supported (L-R) P z hz (by intro l hl; simp [h l hl])

@[simp] theorem evalListCochain_single {V M : Type*} [AddCommGroup M]
    (φ : List V → M) (l : List V) (a : ℤ) :
    evalListCochain φ (Finsupp.single l a) = a • φ l := by
  simp [evalListCochain]

/-- Actual carry closure on every homogeneous integral list chain. -/
theorem listCarryCochain_chain_cocycle {V : Type*} (p k : ℕ) [Fact p.Prime]
    (label : V → ZMod p) (z : OrderedListChain V)
    (hz : z∈Finsupp.supported ℤ ℤ {l | l.length=2*k+2}) :
    evalListCochain (listCarryCochain p k label) (orderedListBoundary V z)=0 := by
  apply listChainMap_zero_of_supported
    ((evalListCochain (listCarryCochain p k label)).comp (orderedListBoundary V)) _ z hz
  intro l hl
  simpa using listCarryCochain_cocycle p k label l hl

/-- The explicit naturality primitive is a genuine scalar cochain identity
on every homogeneous integral list chain. -/
theorem listCarryPrimitive_chain_coboundary {V : Type*} (p k : ℕ) [Fact p.Prime]
    (a b : V → ZMod p) (z : OrderedListChain V)
    (hz : z∈Finsupp.supported ℤ ℤ {l | l.length=2*k+3}) :
    evalListCochain (listCarryPrimitive p k a b) (orderedListBoundary V z)=
      evalListCochain (listCarryCochain p (k+1) b) z -
      evalListCochain (listCarryCochain p (k+1) a) z := by
  apply listChainMaps_eq_of_supported
    ((evalListCochain (listCarryPrimitive p k a b)).comp (orderedListBoundary V))
    (evalListCochain (listCarryCochain p (k+1) b)-evalListCochain (listCarryCochain p (k+1) a))
    _ z hz
  intro l hl
  simpa using listCarryPrimitive_coboundary p k a b l hl

end AsymptoticSierksma
