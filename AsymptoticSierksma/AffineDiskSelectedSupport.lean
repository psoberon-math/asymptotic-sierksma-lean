module
public import AsymptoticSierksma.AffineDiskSelectedWord
public import AsymptoticSierksma.AffineDiskBadFaces

/-! The actual score-selected affine test section is nonzero on every bad
input facet, including all boundary points of its staircase simplices. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

theorem affineDiskGoodWord_of_selected_zero {n m r p d:ℕ} [NeZero p] [NeZero r]
    {F D:Type*} [Fintype F] [Fintype D]
    (x:Fin (n+1)→D→ℝ)
    (hbounded:∀part,SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (e:(ZMod p⊕F)≃Fin r)
    (state:Fin (n+1)→Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u:Fin (m+1)→ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ZMod p)
    (weight:RealSimplex (Fin (n+1)))
    (hz:(∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))=0) :
    AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u := by
  obtain ⟨hs,hc⟩ := affineDiskSelectedWord_zero_witness x e state u o t weight hz
  exact ⟨o,affineDiskSelectedWord x e state u o t,affineDiskMovingLabels e,
    hs,hbounded _ hs,hc⟩

/-- The actual selected test section never vanishes above a bad word;
no generic replacement section or abstract support hypothesis is used. -/
theorem affineDiskSelectedSection_ne_zero_of_bad {n m r p d:ℕ} [NeZero p] [NeZero r]
    {F D:Type*} [Fintype F] [Fintype D]
    (x:Fin (n+1)→D→ℝ)
    (hbounded:∀part,SuccessfulColoring (Fin (n+1)) (Fin r) (affineSimplexMap x) part→
      ColoringBlocksBounded (d+1) part)
    (e:(ZMod p⊕F)≃Fin r)
    (state:Fin (n+1)→Option (affineEuclideanFixedSpace (ZMod p) F (Option D)))
    (u:Fin (m+1)→ZMod p) (o:AffineDiskStepOrder n m) (t:Fin (n+1)→ZMod p)
    (hb:¬AffineDiskGoodWord (r:=r) d (affineSimplexMap x) t u)
    (weight:RealSimplex (Fin (n+1))) :
    (∑j,weight.val j • affineSarkariaEuclideanVertex x j
      (affineDiskSelectedColor x j (state j) (u (affineDiskInputPosition o j)+t j)))≠0 := by
  intro hz
  exact hb (affineDiskGoodWord_of_selected_zero x hbounded e state u o t weight hz)

end AsymptoticSierksma
