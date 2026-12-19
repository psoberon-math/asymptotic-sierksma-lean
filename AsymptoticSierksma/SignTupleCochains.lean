module
public import AsymptoticSierksma.UniformTupleCup
public import AsymptoticSierksma.SignRoot
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual sign edge on arbitrary labeled vertices. -/
def signTupleEdge {V : Type*} (a : V → ZMod 2) : TupleCochain (ZMod 2) V 1 :=
  fun c => signEdge (a (c 0)) (a (c 1))

/-- Its actual vertex correction under a change of equivariant labels. -/
def signTupleCorrection {V : Type*} (a b : V → ZMod 2) : TupleCochain (ZMod 2) V 0 :=
  fun c => a (c 0)-b (c 0)

theorem signTupleEdge_closed {V : Type*} (a : V → ZMod 2) :
    tupleCoboundary (ZMod 2) V 1 (signTupleEdge a)=0 := by
  funext c
  simp [tupleCoboundary,signTupleEdge,Fin.sum_univ_succ,signEdge_eq_sub,Fin.succAbove]
  ring_nf
  change -(a (c 2)*(0 : ZMod 2))+a (c 0)*0=0
  simp

theorem signTupleCorrection_coboundary {V : Type*} (a b : V → ZMod 2) :
    tupleCoboundary (ZMod 2) V 0 (signTupleCorrection a b)=signTupleEdge b-signTupleEdge a := by
  funext c
  simp [tupleCoboundary,signTupleCorrection,signTupleEdge,Fin.sum_univ_succ,signEdge_eq_sub,Fin.succAbove]
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  abel

/-- The generic finite AW family is the literal consecutive sign product. -/
theorem uniformTupleCup_sign {V : Type*} (n : ℕ) (a : V → ZMod 2)
    (c : Fin ((0+1)*n+1) → V) :
    uniformTupleCup 0 n (fun _ => signTupleEdge a) c=
      signCupCoefficient n (fun i => a (c ⟨i.val,by simpa using i.isLt⟩)) := by
  induction n with
  | zero => simp [uniformTupleCup,signCupCoefficient]
  | succ n ih =>
    rw [uniformTupleCup,ih]
    unfold signCupCoefficient
    rw [Fin.prod_univ_succ]
    simp only [signTupleEdge]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1 <;> congr 1 <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment] <;> omega

/-- Explicit naturality primitive for the (n+1)-fold sign cup product. -/
def signTuplePrimitive {V : Type*} (n : ℕ) (a b : V → ZMod 2) : TupleCochain (ZMod 2) V n := fun c=>
    uniformTupleCupPrimitive 0 n (fun _ => signTupleEdge b) (fun _ => signTupleEdge a)
      (fun _ => signTupleCorrection a b)
      (fun i=>c ⟨i.val,by simpa only [Nat.zero_add,Nat.one_mul,Nat.add_zero] using i.isLt⟩)

/-- The sign cup power is a cocycle on all tuples, including degeneracies. -/
theorem signCupCoefficient_cocycle {V : Type*} (n : ℕ) (a : V → ZMod 2)
    (c : Fin (n+2) → V) :
    (∑ i : Fin (n+2), (-1:ZMod 2)^i.val *
      signCupCoefficient n (fun j => a (c (i.succAbove j))))=0 := by
  have h := congrFun (uniformTupleCup_closed 0 n (fun _ => signTupleEdge a)
    (fun _ => signTupleEdge_closed a))
    (fun i : Fin ((0+1)*n+2)=>c ⟨i.val,by omega⟩)
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at h
  simp_rw [uniformTupleCup_sign] at h
  convert h using 1
  apply Fintype.sum_equiv (finCongr (by omega : n+2=(0+1)*n+2))
  intro i
  congr 1
  congr 1
  funext j
  apply congrArg a
  apply congrArg c
  apply Fin.ext
  simp only [finCongr_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_cast,Fin.val_succ]
  split_ifs <;> rfl

/-- Genuine alternating boundary of the explicit finite sign transgression. -/
theorem signTuplePrimitive_coboundary {V : Type*} (n : ℕ) (a b : V → ZMod 2)
    (c : Fin (n+2) → V) :
    (∑ i : Fin (n+2), (-1:ZMod 2)^i.val *
      signTuplePrimitive n a b (fun j => c (i.succAbove j)))=
      signCupCoefficient (n+1) (fun i => b (c i))-
        signCupCoefficient (n+1) (fun i => a (c i)) := by
  have h := uniformTupleCupPrimitive_coboundary 0 n
    (fun _ => signTupleEdge b) (fun _ => signTupleEdge a) (fun _ => signTupleCorrection a b)
    (fun _ => signTupleCorrection_coboundary a b) (fun _ => signTupleEdge_closed b)
    (fun _ => signTupleEdge_closed a)
    (fun i => c ⟨i.val,by simpa using i.isLt⟩)
  simp only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk] at h
  simp_rw [uniformTupleCup_sign] at h
  convert h using 1
  · apply Fintype.sum_equiv (finCongr (by omega : n+2=(0+1)*n+0+2))
    intro i
    simp only [signTuplePrimitive]
    congr 1
    congr 1
    funext j
    apply congrArg c
    apply Fin.ext
    simp only [finCongr_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_cast,Fin.val_succ]
    split_ifs <;> rfl
  · congr 1 <;> congr 1 <;> funext i <;> apply congrArg _ <;>
      apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

/-- Simultaneous translation of both label choices fixes the explicit sign primitive. -/
theorem signTuplePrimitive_translate {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (t : ZMod 2) (c : Fin (n+1)→V) :
    signTuplePrimitive n (fun v=>a v+t) (fun v=>b v+t) c=signTuplePrimitive n a b c := by
  have he (a : V→ZMod 2) : signTupleEdge (fun v=>a v+t)=signTupleEdge a := by
    funext c
    exact signEdge_translate _ _ t
  have hc : signTupleCorrection (fun v=>a v+t) (fun v=>b v+t)=signTupleCorrection a b := by
    funext c
    exact add_sub_add_right_eq_sub _ _ _
  simp only [signTuplePrimitive,he,hc]

theorem tupleSegment_comp {V W : Type*} {N : ℕ} (f : V→W) (c : Fin (N+1)→V)
    (s q : ℕ) (h : s+q≤N) :
    tupleSegment (fun i=>f (c i)) s q h=fun i=>f (tupleSegment c s q h i) := rfl

/-- Finite AW tuple products commute with every vertex map, allowing repeated images. -/
theorem uniformTupleCup_comp {F V W : Type*} [Field F] (e n : ℕ)
    (u : Fin n→TupleCochain F W (e+1)) (f : V→W) (c : Fin ((e+1)*n+1)→V) :
    uniformTupleCup e n u (fun i=>f (c i))=
      uniformTupleCup e n (fun j v=>u j (fun i=>f (v i))) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCup,tupleSegment_comp,ih]

/-- The explicit finite AW transgression commutes with every vertex map. -/
theorem uniformTupleCupPrimitive_comp {F V W : Type*} [Field F] (e n : ℕ)
    (u v : Fin (n+1)→TupleCochain F W (e+1)) (a : Fin (n+1)→TupleCochain F W e)
    (f : V→W) (c : Fin ((e+1)*n+e+1)→V) :
    uniformTupleCupPrimitive e n u v a (fun i=>f (c i))=
      uniformTupleCupPrimitive e n (fun j x=>u j (fun i=>f (x i)))
        (fun j x=>v j (fun i=>f (x i))) (fun j x=>a j (fun i=>f (x i))) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformTupleCupPrimitive,tupleSegment_comp,uniformTupleCup_comp,ih]

/-- The actual sign primitive is natural in the original vertex labels. -/
theorem signTuplePrimitive_comp {V W : Type*} (n : ℕ) (a b : W→ZMod 2)
    (f : V→W) (c : Fin (n+1)→V) :
    signTuplePrimitive n a b (fun i=>f (c i))=
      signTuplePrimitive n (fun v=>a (f v)) (fun v=>b (f v)) c := by
  unfold signTuplePrimitive
  rw [uniformTupleCupPrimitive_comp]
  rfl

end AsymptoticSierksma
