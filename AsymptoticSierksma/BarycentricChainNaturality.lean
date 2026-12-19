module
public import AsymptoticSierksma.BarycentricChainSupport

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Subdivision commutes with every vertex map, including group actions.
Possible repeated vertices remain in the unnormalized ordered chain model. -/
theorem barycentricChainMap_natural {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (n : ℕ) (z : OrderedListChain V) :
    orderedListChainMap (Finset.image f) (barycentricChainMap V n z) =
      barycentricChainMap W n (orderedListChainMap f z) := by
  induction n generalizing z with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a => simp [barycentricChainWord]
  | succ n ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      simp only [barycentricChainMap_single, orderedListChainMap_single, map_smul,
        barycentricChainWord_succ, orderedListChainMap_cone, ih,
        orderedListChainMap_boundaryWord]
      have he : Finset.image f l.toFinset = (l.map f).toFinset := by
        ext w
        simp
      rw [he]

end AsymptoticSierksma
