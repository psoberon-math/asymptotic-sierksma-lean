module
public import AsymptoticSierksma.TargetFaceLabels
public import AsymptoticSierksma.SignRoot

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- One repeated adjacent color kills the actual sign-edge cup product. -/
theorem binarySignCup_adjacent_zero (n : ℕ) (c : Fin (n+1) → ZMod 2)
    (j : Fin n) (hj : c j.castSucc=c j.succ) : signCupCoefficient n c=0 := by
  unfold signCupCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [signEdge,hj]

/-- At two colors each target boundary block contributes at most one vertex.
A full descending face chain therefore has zero top sign cup value. -/
theorem binaryTargetFace_signCup_zero (B : Type*) [Fintype B]
    (n : ℕ) (hdim : n=Fintype.card B)
    (label : PrimeTargetFace 2 B → ZMod 2)
    (s : Fin (n+1) → PrimeTargetFace 2 B) (hs : Antitone (fun i => (s i).val)) :
    signCupCoefficient n (fun i => label (s i))=0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq n (fun i => (s i).val) hs
    (fun i => (s i).property.1) (fun i => by
      simpa only [hdim,show 2-1=1 from rfl,Nat.mul_one] using prime_target_face_card_le 2 B (s i))
  exact binarySignCup_adjacent_zero n _ j (congrArg label (Subtype.ext hj))

/-- The actual barycentric image of a finite simplicial selector has zero
sign cup in the counted top degree, with arbitrary repeated image faces. -/
theorem selectorFaceImage_sign_zero {V B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (hdim : n=Fintype.card B) (K : PreAbstractSimplicialComplex V)
    (a : V → B × ZMod 2)
    (ha : ∀ s∈K,s.image a∈boundaryJoinComplex B (ZMod 2))
    (label : BarycentricVertex (boundaryJoinComplex B (ZMod 2)) → ZMod 2)
    (s : Fin (n+1) → BarycentricVertex K) (hs : Antitone (fun i => (s i).val)) :
    signCupCoefficient n (fun i => label (selectorFaceImage K a ha (s i)))=0 :=
  binaryTargetFace_signCup_zero B n hdim label (fun i => selectorFaceImage K a ha (s i))
    (fun i j hij => selectorFaceImage_mono K a ha _ _ (hs hij))

end AsymptoticSierksma
