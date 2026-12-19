module
public import AsymptoticSierksma.AffineDiskAction
public import AsymptoticSierksma.AffineDiskCharacterTransport
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable (C F J : Type*) [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]

/-- The orthogonal translation action on the actual Euclidean output arrays. -/
@[instance_reducible] def affineDiskTargetAction :
    DistribMulAction (Multiplicative C) (EuclideanSpace ℝ ((C ⊕ F) × J)) where
  smul g := affineEuclideanRelabel (affineDiskColorShift C F g.toAdd)
  one_smul v := by
    ext ⟨c,j⟩
    change v ((affineDiskColorShift C F 0).symm c,j) = v (c,j)
    cases c with
    | inl c => change v (.inl (c + -0),j)=v (.inl c,j); simp
    | inr f => rfl
  mul_smul g h v := by
    ext ⟨c,j⟩
    cases c with
    | inl c =>
      change v (.inl (c + -(g.toAdd + h.toAdd)),j) = v (.inl ((c + -g.toAdd) + -h.toAdd),j)
      rw [show c + -(g.toAdd+h.toAdd) = (c + -g.toAdd) + -h.toAdd by abel]
    | inr f => rfl
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _

theorem affineDiskTargetComm :
    letI := affineDiskTargetAction C F J
    SMulCommClass (Multiplicative C) ℝ (EuclideanSpace ℝ ((C ⊕ F) × J)) := by
  letI := affineDiskTargetAction C F J
  exact ⟨fun g t x => (affineEuclideanRelabel (affineDiskColorShift C F g.toAdd)).map_smul t x⟩

variable (p : ℕ) [NeZero p]

def affineDiskOneAxis : AffinePartialColors p 1 F ≃ ZMod p ⊕ F :=
  Equiv.sumCongr (Equiv.funUnique (Fin 1) _) (Equiv.refl F)

/-- Identify the genuine nonzero reduced fixed/moving output with the
one-axis Fourier chart target, coordinate for coordinate. -/
def affineDiskNonzeroTarget (v : EuclideanSpace ℝ ((ZMod p ⊕ F) × J))
    (hs : v∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : v≠0) :
    AffinePartialTarget p 1 F J :=
  ⟨fun c j => v (affineDiskOneAxis F p c,j),by
    constructor
    · intro j
      exact (Equiv.sum_comp (affineDiskOneAxis F p) (fun c => v (c,j))).trans (hs j)
    · intro h
      apply hv
      ext ⟨c,j⟩
      have he := congrFun (congrFun h ((affineDiskOneAxis F p).symm c)) j
      change v (c,j) = 0
      simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using he⟩

theorem affineDiskNonzeroTarget_translate (v : EuclideanSpace ℝ ((ZMod p ⊕ F) × J))
    (hs : v∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : v≠0) (g : ZMod p)
    (hs' : affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g) v∈
      affineEuclideanReducedSpace (ZMod p ⊕ F) J)
    (hv' : affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g) v ≠ 0) :
    affineDiskNonzeroTarget F J p _ hs' hv' =
      affinePartialTranslate p 1 F J (fun _ => g) (affineDiskNonzeroTarget F J p v hs hv) := by
  apply Subtype.ext
  funext c j
  cases c with
  | inr f => rfl
  | inl s =>
    change v (.inl (s default + -g),j) = v (.inl (s default - g),j)
    rw [sub_eq_add_neg]

theorem affineDiskNonzeroTarget_continuous {X : Type*} [TopologicalSpace X]
    (v : X → EuclideanSpace ℝ ((ZMod p ⊕ F) × J)) (h : Continuous v)
    (hs : ∀ x, v x∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : ∀x,v x≠0) :
    Continuous (fun x => affineDiskNonzeroTarget F J p (v x) (hs x) (hv x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro c
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 _ _).comp h
end AsymptoticSierksma
