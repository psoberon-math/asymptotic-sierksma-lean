module
public import AsymptoticSierksma.PrimeCountFromPrimitive
public import AsymptoticSierksma.ProductPullbackNorm
public import AsymptoticSierksma.BinaryCounting

/-! Finite interface between a constructed geometric primitive and the
already certified product count. Every remaining premise is displayed. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Subtracting any actual original coboundary preserves a product reference
modulo partial norms, after every independent position shift. -/
theorem staircase_root_sub_coboundary_bridge (p m : ℕ) [Fact p.Prime]
    (k : Fin m→ℕ) (hk : ∀i,0<k i) (hN : 0<∑i,2*k i)
    (E : OrderedJoinCochain (ZMod p) (Fin m→ZMod p) (∑i,2*k i) (∑i,2*k i))
    (v : OrderedJoinCochain (ZMod p) (Fin m→ZMod p) (∑i,2*k i) ((∑i,2*k i)-1))
    (η : (Fin (∑i,2*k i)→(Fin m→ZMod p))→ZMod p)
    (hE : ∀t,∃z∈rootedProductErrors p k,
      productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
        (shiftedStaircaseProductCochain p k E t)=η t • rootedProductReference p k+z) :
    ∀t,∃z∈rootedProductErrors p k,
      staircaseExpandedRoot p k
        (E-topCoboundary (ZMod p) (Fin m→ZMod p) (∑i,2*k i) hN v) t =
          η t • rootedProductReference p k+z := by
  letI : AddCommGroup (RootedProductSpace p k) := Module.addCommMonoidToAddCommGroup (ZMod p)
  intro t
  obtain ⟨z,hz,he⟩ := hE t
  let e := productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
    (shiftedStaircaseProductCochain p k
      (topCoboundary (ZMod p) (Fin m→ZMod p) (∑i,2*k i) hN v) t)
  have hemem : e∈rootedProductErrors p k :=
    staircase_root_shifted_coboundary_mem_errors (ZMod p) (ZMod p) m (fun i=>2*k i)
      (fun i=>Nat.mul_pos (Nat.succ_pos 1) (hk i)) hN (Fin.cons 0 t) v
  refine ⟨z-e,(rootedProductErrors p k).sub_mem hz hemem,?_⟩
  rw [←productRoot_shiftedStaircase]
  change productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
    (staircaseProductPullback (ZMod p) (ZMod p) (fun i=>2*k i) (fun i=>2*k i)
      (positionShiftCochain (ZMod p) (Fin m→ZMod p) _ _ (Fin.cons 0 t) (E- _))) = _
  rw [map_sub,map_sub,map_sub]
  change productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
    (shiftedStaircaseProductCochain p k E t)-e= _
  rw [he]
  abel

/-- All finite count and support steps follow from a genuine local primitive
and the explicit reference-class staircase calculation. This interface remains
conditional until the two geometric/reference inputs are supplied. -/
theorem odd_product_count_of_zeroFree_list_primitive (p m : ℕ) [Fact p.Prime]
    (hp : 2<p) (k : Fin m→ℕ) (hk : ∀i,0<k i) (hN : 0<∑i,2*k i)
    {D : Type*} (f : RealSimplex (Fin ((∑i,2*k i)+1))→D→ℝ)
    (E : OrderedJoinCochain (ZMod p) (Fin m→ZMod p) (∑i,2*k i) (∑i,2*k i))
    (φ : List (Fin ((∑i,2*k i)+1)×(Fin m→ZMod p))→ZMod p)
    (hinv : ∀σ:OrderedJoinFace (∑i,2*k i) ((∑i,2*k i)-1) (Fin m→ZMod p),
      zeroFreeOrderedFace (∑i,2*k i) f _ σ → ∀t,φ (σ.translate t).vertexWord=φ σ.vertexWord)
    (hprimitive : ∀σ:OrderedJoinFace (∑i,2*k i) (∑i,2*k i) (Fin m→ZMod p),
      zeroFreeOrderedFace (∑i,2*k i) f _ σ →
        E σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord))
    (η : (Fin (∑i,2*k i)→(Fin m→ZMod p))→ZMod p) (hη : ∀t,η t≠0)
    (hE : ∀t,∃z∈rootedProductErrors p k,
      productRoot (ZMod p) (ZMod p) (Fin m) (fun i=>2*k i)
        (shiftedStaircaseProductCochain p k E t)=η t • rootedProductReference p k+z) :
    (p^m)^(∑i,2*k i) ≤ 4^(∑i,2*k i) * Nat.multinomial Finset.univ (fun i=>2*k i) *
      Nat.factorial (p^m-1) *
      (successfulColoringPartitions (0:Fin ((∑i,2*k i)+1)) (0:Fin m→ZMod p)
        (SuccessfulColoring (Fin ((∑i,2*k i)+1)) (Fin m→ZMod p) f)).card := by
  obtain ⟨A,v,hA,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod p) (Fin m→ZMod p) _ hN f E φ hinv hprimitive
  have hbridge := staircase_root_sub_coboundary_bridge p m k hk hN E v η hE
  rw [←hA] at hbridge
  simpa only [Fintype.card_fin] using staircase_partition_count_cleared p k hp f A hs η hη hbridge

end AsymptoticSierksma
