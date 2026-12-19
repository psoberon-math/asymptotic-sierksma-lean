module
public import AsymptoticSierksma.AffineDiskSimplexImage
public import AsymptoticSierksma.AffineDiskPath
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace AsymptoticSierksma

/-- The actual orbit chosen by the nonpositive-score rule. -/
def affineDiskBoundaryOrbit {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) : Option F :=
  match Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) with
  | Sum.inl _ => none
  | Sum.inr c => some c

/-- Apex states use the moving orbit; boundary states use their actual score
choice. The disk simplex never enters the resulting shift constraints. -/
def affineDiskSelectedOrbit {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) : Option (affineEuclideanFixedSpace C F (Option D)) → Option F
  | none => none
  | some v => affineDiskBoundaryOrbit x i v

def affineDiskSelectedColor {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (state : Option (affineEuclideanFixedSpace C F (Option D)))
    (a : C) : C ⊕ F :=
  match affineDiskSelectedOrbit x i state with
  | none => Sum.inl a
  | some f => Sum.inr f

@[simp] theorem affineDiskSelectedColor_apex {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (a : C) :
    affineDiskSelectedColor (F:=F) x i none a=Sum.inl a := rfl

@[simp] theorem affineDiskSelectedColor_boundary {I C F D : Type*}
    [Fintype C] [Nonempty C] [Fintype F] [Fintype D]
    (x : I → D → ℝ) (i : I) (v : affineEuclideanFixedSpace C F (Option D)) (a : C) :
    affineDiskSelectedColor x i (some v) a=affineDiskBoundaryColor x i v a := by
  cases h : Classical.choose (exists_affineSarkariaScore_nonpos x i v.val) <;>
    simp [affineDiskSelectedColor,affineDiskSelectedOrbit,affineDiskBoundaryOrbit,affineDiskBoundaryColor,h]

/-- Color equivalences preserve the genuine original-face success condition. -/
theorem successfulColoring_colorEquiv {I C C' E : Type*}
    [Fintype I] [Fintype C] [Fintype C']
    (f : RealSimplex I → E) (e : C ≃ C') (w : I → C)
    (h : SuccessfulColoring I C f w) :
    SuccessfulColoring I C' f (fun i=>e (w i)) := by
  obtain ⟨u,hs,he⟩ := h
  refine ⟨fun c=>u (e.symm c),?_,fun c d=>he _ _⟩
  intro c i hic
  exact hs _ i (fun hwi=>hic ((congrArg e hwi).trans (e.apply_symm_apply c)))

/-- The actual output word of a ranked selected staircase with arbitrary
independent moving shifts at all original output positions. -/
def affineDiskSelectedWord {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    Fin (n+1) → Fin r := fun j=>e (affineDiskSelectedColor x j (state j)
      (u (affineDiskInputPosition o j)+t j))

def affineDiskMovingLabels {p r : ℕ} [NeZero p] {F : Type*}
    (e : (ZMod p ⊕ F) ≃ Fin r) : ZMod p ↪ Fin r :=
  Function.Embedding.inl.trans e.toEmbedding

theorem affineDiskSelectedWord_eq_outputColor {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    affineDiskSelectedWord x e state u o t=affineDiskOutputColor (affineDiskMovingLabels e)
      (fun f=>e (Sum.inr f)) (fun j=>affineDiskSelectedOrbit x j (state j)) u o t := by
  funext j
  cases h : affineDiskSelectedOrbit x j (state j) <;>
    simp [affineDiskSelectedWord,affineDiskSelectedColor,affineDiskOutputColor,affineDiskMovingLabels,h]

/-- Every selected moving block forces the exact independent shift required by
the disk-independent partition-counting theorem. -/
theorem affineDiskSelectedWord_compatible {n m r p : ℕ} [NeZero p] {F D : Type*}
    [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p) :
    AffineDiskShiftCompatible u o (affineDiskSelectedWord x e state u o t)
      (affineDiskMovingLabels e) t := by
  rw [affineDiskSelectedWord_eq_outputColor]
  apply affineDiskOutputColor_compatible
  intro f c he
  have h : Sum.inr f=Sum.inl c := e.injective he
  cases h

/-- A zero on the actual selected staircase supplies both a successful original
partition and the exact compatible moving-color assignment used in counting. -/
theorem affineDiskSelectedWord_zero_witness {n m r p : ℕ} [NeZero p] [NeZero r]
    {F D : Type*} [Fintype F] [Fintype D]
    (x : Fin (n+1) → D → ℝ) (e : (ZMod p ⊕ F) ≃ Fin r)
    (state : Fin (n+1) → Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u : Fin (m+1) → ZMod p) (o : AffineDiskStepOrder n m) (t : Fin (n+1) → ZMod p)
    (weight : RealSimplex (Fin (n+1)))
    (hz : (∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))=0) :
    SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x)
      (affineDiskSelectedWord x e state u o t) ∧
    AffineDiskShiftCompatible u o (affineDiskSelectedWord x e state u o t)
      (affineDiskMovingLabels e) t := by
  refine ⟨?_,affineDiskSelectedWord_compatible x e state u o t⟩
  let color := fun j=>affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)
  have hsuccess : SuccessfulColoring (Fin (n+1)) (ZMod p ⊕ F) (affineSimplexMap x) color :=
    affineDiskSimplexImage_zero_successful x (Function.Embedding.refl _) color weight color
      (fun _=>rfl) hz
  exact successfulColoring_colorEquiv (affineSimplexMap x) e color hsuccess

end AsymptoticSierksma
