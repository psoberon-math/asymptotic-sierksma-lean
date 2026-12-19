module
public import AsymptoticSierksma.TargetCarryVanishing
public import Mathlib.Data.Fin.Rev
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

theorem antitone_finset_chain_adjacent_eq {A : Type*} (n : ℕ)
    (s : Fin (n+1) → Finset A) (hs : Antitone s)
    (hne : ∀ i, (s i).Nonempty) (hcard : ∀ i, (s i).card ≤ n) :
    ∃ j : Fin n, s j.castSucc = s j.succ := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq n (fun i => s i.rev)
    (fun i k hik => hs (Fin.rev_le_rev.mpr hik)) (fun i => hne i.rev) (fun i => hcard i.rev)
  exact ⟨j.rev,by simpa only [Fin.rev_castSucc,Fin.rev_succ] using hj.symm⟩

/-- The actual cone-prefix subdivision lists run in decreasing face order;
the same counted dimension therefore forces their carry cup coefficient to zero. -/
theorem prime_target_antitone_chain_carry_eq_zero (p k : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (hdim : 2*k=Fintype.card B*(p-1)) (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p B) (hs : Antitone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq (2*k) (fun i => (s i).val) hs
    (fun i => (s i).property.1) (fun i => by rw [hdim]; exact prime_target_face_card_le p B (s i))
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

end AsymptoticSierksma
