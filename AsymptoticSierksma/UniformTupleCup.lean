module
public import AsymptoticSierksma.UniformCupFamily
public import AsymptoticSierksma.TupleCupPrimitive
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
@[simp] theorem OrderedJoinFace.castDegree_positions {N q r : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) (h : q=r) (i : Fin (r+1)) :
    (σ.castDegree h).positions i=σ.positions (Fin.cast (congrArg (fun n=>n+1) h.symm) i) := by
  subst r
  rfl

variable {F V : Type*} [Field F]

/-- A fixed ordered family of AW factors on arbitrary vertex tuples. -/
def uniformTupleCup (e : ℕ) : (n : ℕ) → (Fin n → TupleCochain F V (e+1)) →
    TupleCochain F V ((e+1)*n)
  | 0,_,_ => 1
  | n+1,u,c => u 0 (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega))*
      uniformTupleCup e n (fun i => u i.succ)
        (tupleSegment c (e+1) ((e+1)*n) (by simp only [Nat.mul_succ]; omega))

/-- The explicit finite-family AW transgression on arbitrary tuples. -/
def uniformTupleCupPrimitive (e : ℕ) : (n : ℕ) →
    (Fin (n+1) → TupleCochain F V (e+1)) →
    (Fin (n+1) → TupleCochain F V (e+1)) →
    (Fin (n+1) → TupleCochain F V e) → TupleCochain F V ((e+1)*n+e)
  | 0,_,_,a,c => a 0 (tupleSegment c 0 e (by simp))
  | n+1,u,v,a,c =>
      a 0 (tupleSegment c 0 e (by simp only [Nat.mul_succ]; omega))*
        uniformTupleCup e (n+1) (fun i => u i.succ)
          (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) +
      (-1:F)^(e+1)*v 0 (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ]; omega))*
        uniformTupleCupPrimitive e n (fun i => u i.succ) (fun i => v i.succ) (fun i => a i.succ)
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ]; omega))

/-- The finite ordered quotient product has exactly the tuple AW formula. -/
theorem uniformCupFamily_tupleLiftAt_apply {N : ℕ} (e n : ℕ)
    (c : Fin (N+1) → V) (u : Fin n → TupleCochain F V (e+1))
    (σ : OrderedJoinFace N ((e+1)*n) ℤ) :
    uniformCupFamily F ℤ N e n (fun i => tupleLiftAt c (u i)) σ=
      uniformTupleCup e n u (fun i => c (σ.positions i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uniformCupFamily,cochainDegreeEquiv_apply,orderedCup_apply,
      OrderedJoinFace.segment_castDegree,ih]
    rfl

/-- The finite quotient transgression evaluates to the explicit tuple one. -/
theorem uniformCupFamilyPrimitive_tupleLiftAt_apply {N : ℕ} (e n : ℕ)
    (c : Fin (N+1) → V) (u v : Fin (n+1) → TupleCochain F V (e+1))
    (a : Fin (n+1) → TupleCochain F V e)
    (σ : OrderedJoinFace N ((e+1)*n+e) ℤ) :
    uniformCupFamilyPrimitive F ℤ N e n
      (fun i => tupleLiftAt c (u i)) (fun i => tupleLiftAt c (v i)) (fun i => tupleLiftAt c (a i)) σ=
      uniformTupleCupPrimitive e n u v a (fun i => c (σ.positions i)) := by
  induction n with
  | zero =>
    simp only [uniformCupFamilyPrimitive,cochainDegreeEquiv_apply,uniformTupleCupPrimitive]
    simp only [tupleLiftAt,OrderedJoinFace.castDegree_positions]
    congr 1
    funext i
    apply congrArg c
    apply congrArg σ.positions
    apply Fin.ext
    simp [tupleSegment]
  | succ n ih =>
    simp only [uniformCupFamilyPrimitive,cochainDegreeEquiv_apply,orderedCupPrimitive,
      Submodule.coe_add,Pi.add_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
      orderedCup_apply,OrderedJoinFace.segment_castDegree,ih,uniformCupFamily_tupleLiftAt_apply]
    simp only [tupleLiftAt,OrderedJoinFace.castDegree_positions]
    dsimp [uniformTupleCupPrimitive,tupleLiftAt,OrderedJoinFace.segment]
    unfold tupleSegment
    ring

/-- The actual finite tuple cup product of closed factors is closed. -/
theorem uniformTupleCup_closed (e n : ℕ) (u : Fin n → TupleCochain F V (e+1))
    (hu : ∀ i, tupleCoboundary F V (e+1) (u i)=0) :
    tupleCoboundary F V ((e+1)*n) (uniformTupleCup e n u)=0 := by
  funext c
  have h := congrArg (fun z : OrderedJoinCochain F ℤ ((e+1)*n+1) ((e+1)*n+1) =>
    z (OrderedJoinFace.top (fun _ => (0:ℤ))))
    (uniformCupFamily_closed F ℤ ((e+1)*n+1) e n (fun i => tupleLiftAt c (u i))
      (by intro i; rw [tupleLiftAt_coboundary,hu]; rfl))
  rw [joinCoboundary_apply] at h
  simp_rw [uniformCupFamily_tupleLiftAt_apply] at h
  exact h

/-- The finite ordered product changes by the boundary of the explicit
primitive, with no assumptions on relations among the factors. -/
theorem uniformTupleCupPrimitive_coboundary (e n : ℕ)
    (u v : Fin (n+1) → TupleCochain F V (e+1)) (a : Fin (n+1) → TupleCochain F V e)
    (ha : ∀ i, tupleCoboundary F V e (a i)=u i-v i)
    (hu : ∀ i, tupleCoboundary F V (e+1) (u i)=0)
    (hv : ∀ i, tupleCoboundary F V (e+1) (v i)=0)
    (c : Fin ((e+1)*n+e+2) → V) :
    tupleCoboundary F V ((e+1)*n+e) (uniformTupleCupPrimitive e n u v a) c=
      uniformTupleCup e (n+1) u (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) -
      uniformTupleCup e (n+1) v (tupleSegment c 0 ((e+1)*(n+1)) (by simp only [Nat.mul_succ]; omega)) := by
  have h := congrArg (fun z : OrderedJoinCochain F ℤ ((e+1)*n+e+1) ((e+1)*n+e+1) =>
    z (OrderedJoinFace.top (fun _ => (0:ℤ))))
    (uniformCupFamilyPrimitive_coboundary F ℤ ((e+1)*n+e+1) e n
      (fun i => tupleLiftAt c (u i)) (fun i => tupleLiftAt c (v i)) (fun i => tupleLiftAt c (a i))
      (by intro i; rw [tupleLiftAt_coboundary,ha]; rfl)
      (by intro i; rw [tupleLiftAt_coboundary,hu]; rfl)
      (by intro i; rw [tupleLiftAt_coboundary,hv]; rfl))
  rw [joinCoboundary_apply] at h
  simp_rw [uniformCupFamilyPrimitive_tupleLiftAt_apply] at h
  simp only [cochainDegreeEquiv_apply,Submodule.coe_sub,Pi.sub_apply] at h
  simp_rw [uniformCupFamily_tupleLiftAt_apply] at h
  convert h using 1
  · rfl
  · congr 1 <;> congr 1 <;> funext i <;>
      simp [tupleSegment,OrderedJoinFace.top,OrderIso.refl]

end AsymptoticSierksma
