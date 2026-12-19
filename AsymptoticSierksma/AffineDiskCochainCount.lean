module
public import AsymptoticSierksma.AffineDiskPartitions
public import AsymptoticSierksma.RootedSupport

/-! The exact affine all-r count from the genuine relative cyclic cochain.
The relative disk construction must supply the displayed cohomology identity
and zero witness; the rank and all counting steps are proved here. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- The actual rooted support estimate is unchanged by a displayed degree equality. -/
theorem rooted_carry_support_lower_bound_cast (p k m : ℕ) [Fact p.Prime]
    (hp:2<p) (hk:0<k) (hm:m=2*k)
    (u:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η:ZMod p) (hη:η≠0)
    (hcohomology:∃v:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u=η • carryCupCochain p k+
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    p^m≤4^m*(Finset.univ.filter (fun w:Fin m→ZMod p=>
      u (OrderedJoinFace.top (Fin.cons 0 (fun j:Fin (2*k)=>w (j.cast hm.symm))))≠0)).card := by
  subst m
  simpa only [Fin.cast_refl,id_eq,rootedCoefficientSupport,coefficientSupport] using
    rooted_carry_support_lower_bound p k hp hk u η hη hcohomology

/-- All rank, staircase-order, moving-assignment and independent-shift
steps give the literal affine estimate for actual unordered partitions.
Only the relative disk cochain comparison and its actual zero witness remain inputs. -/
theorem affineDisk_partition_count_of_cohomologous_cochains (r p d k : ℕ)
    [Fact p.Prime] [NeZero r] (hp:2<p) (hpr:p≤r) (hk:0<k)
    (hdim:(p-1)*(d+1)=2*k) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→D)
    (u:(Fin ((r-1)*(d+1)+1)→ZMod p)→
      OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η:(Fin ((r-1)*(d+1)+1)→ZMod p)→ZMod p) (hη:∀t,η t≠0)
    (hcohomology:∀t,∃v:OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t=η t • carryCupCochain p k+
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hzero:∀t w,u t (OrderedJoinFace.top (Fin.cons 0 w))≠0→
      ∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (part:Fin ((r-1)*(d+1)+1)→Fin r) (assignment:ZMod p ↪ Fin r),
        SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
          ColoringBlocksBounded (d+1) part ∧
          AffineDiskShiftCompatible (Fin.cons 0 (fun j=>w (j.cast hdim))) o part assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  let good := fun t (w:Fin ((p-1)*(d+1))→ZMod p)=>
    u t (OrderedJoinFace.top (Fin.cons 0 (fun j=>w (j.cast hdim.symm))))≠0
  apply affineDisk_partition_count_of_support r p d hpr f good
  · intro t
    have h := rooted_carry_support_lower_bound_cast p k _ hp hk hdim (u t) (η t) (hη t)
      (hcohomology t)
    convert h using 1
    congr 2
    ext w
    simp [good]
  · intro t w hw
    obtain ⟨o,part,assignment,hs,hb,hc⟩ := hzero t (fun j=>w (j.cast hdim.symm)) hw
    refine ⟨o,part,assignment,hs,hb,?_⟩
    convert hc using 1
    congr 2

end AsymptoticSierksma
