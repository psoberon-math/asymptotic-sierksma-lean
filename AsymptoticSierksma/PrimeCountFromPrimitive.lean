module
public import AsymptoticSierksma.OrderedJoinZeroFree
public import AsymptoticSierksma.SingleSupportedPrime

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The finite primitive-to-support interface in any positive top dimension. -/
theorem supported_top_cochain_of_zeroFree_list_primitive
    (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (n : ℕ) (hn : 0<n) {D : Type*} (f : RealSimplex (Fin (n+1)) → D → ℝ)
    (reference : OrderedJoinCochain F H n n)
    (φ : List (Fin (n+1) × H) → F)
    (hinv : ∀ (σ : OrderedJoinFace n (n-1) H), zeroFreeOrderedFace n f (n-1) σ →
      ∀ t : H, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace n n H), zeroFreeOrderedFace n f n σ →
      reference σ = evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃ (u : OrderedJoinCochain F H n n) (v : OrderedJoinCochain F H n (n-1)),
      u = reference - topCoboundary F H n hn v ∧
      ∀ w : Fin (n+1) → H, u (OrderedJoinFace.top w) ≠ 0 →
        SuccessfulColoring (Fin (n+1)) H f w := by
  cases n with
  | zero => omega
  | succ b =>
    simpa only [Nat.succ_sub_one,topCoboundary,
      cochainDegreeEquiv,LinearEquiv.refl_toLinearMap,LinearMap.id_comp] using
      supported_cochain_of_zeroFree_list_primitive F H b f reference φ hinv hprimitive

/-- All finite counting is discharged once the explicitly stated geometric
list primitive has been constructed. This is a conditional theorem, not an
end-to-end assertion of the primitive's existence. -/
theorem prime_count_of_zeroFree_list_primitive (p k : ℕ) [Fact p.Prime]
    (hp : 2<p) (hk : 0<k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D → ℝ)
    (φ : List (Fin (2*k+1) × ZMod p) → ZMod p)
    (hinv : ∀ (σ : OrderedJoinFace (2*k) (2*k-1) (ZMod p)),
      zeroFreeOrderedFace (2*k) f (2*k-1) σ →
      ∀ t : ZMod p, φ (σ.translate t).vertexWord = φ σ.vertexWord)
    (hprimitive : ∀ (σ : OrderedJoinFace (2*k) (2*k) (ZMod p)),
      zeroFreeOrderedFace (2*k) f (2*k) σ →
      carryCupCoefficient p k σ.colors =
        evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    p^(2*k) ≤ 4^(2*k) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card) := by
  obtain ⟨u,v,hu,hs⟩ := supported_top_cochain_of_zeroFree_list_primitive
    (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) f
    (carryCupCochain p k) φ hinv hprimitive
  have hb := prime_partition_count_of_supported_cochain p k hp hk f u 1 one_ne_zero
    (by
      refine ⟨-v, ?_⟩
      rw [map_neg,one_smul]
      simpa only [sub_eq_add_neg] using hu)
    (fun w => hs (Fin.cons 0 w))
  apply (nat_rank_bound_iff_rational p (2*k) _).mpr
  simpa only [Nat.cast_mul] using hb

end AsymptoticSierksma
