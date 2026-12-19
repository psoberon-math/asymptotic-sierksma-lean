module
public import AsymptoticSierksma.AffineDiskIntervalOrientation
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Pull back a tuple cochain to the actual interval product. -/
def affineIntervalLift {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) : TupleCochain F (V×Fin 2) m :=
  fun c => u (fun i => (c i).1)

/-- The genuine zero-cochain assigning the endpoints their values zero and one. -/
def affineIntervalCoordinate (F V : Type*) [Field F] : TupleCochain F (V×Fin 2) 0 :=
  fun c => ((c 0).2.val:F)

@[simp] theorem affineIntervalCoordinate_boundary (F V : Type*) [Field F]
    (c : Fin 2→V×Fin 2) :
    tupleCoboundary F (V×Fin 2) 0 (affineIntervalCoordinate F V) c =
      (c 1).2.val-(c 0).2.val := by
  simp [tupleCoboundary,affineIntervalCoordinate,Fin.sum_univ_succ,Fin.succAbove,sub_eq_add_neg]

theorem affineIntervalSuspension_eq_cup {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) :
    affineIntervalSuspension u = tupleCup (affineIntervalLift u)
      (tupleCoboundary F (V×Fin 2) 0 (affineIntervalCoordinate F V)) := by
  funext c
  rw [tupleCup,affineIntervalCoordinate_boundary]
  simp only [affineIntervalSuspension,affineIntervalLift,tupleSegment,Nat.zero_add,Nat.add_zero]
  rfl

theorem affineIntervalLift_closed {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (hu : tupleCoboundary F V m u=0) :
    tupleCoboundary F (V×Fin 2) m (affineIntervalLift u)=0 := by
  funext c
  exact congrFun hu (fun i => (c i).1)

/-- Suspension is a genuine cocycle whenever the original cochain is. -/
theorem affineIntervalSuspension_closed {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (hu : tupleCoboundary F V m u=0) :
    tupleCoboundary F (V×Fin 2) (m+1) (affineIntervalSuspension u)=0 := by
  rw [affineIntervalSuspension_eq_cup]
  exact tupleCup_closed _ _ (affineIntervalLift_closed u hu)
    (tupleCoboundary_squared F (V×Fin 2) 0 _)

/-- Explicit primitive, normalized to vanish at the bottom endpoint. -/
def affineIntervalRelativePrimitive {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) : TupleCochain F (V×Fin 2) m :=
  (-1:F)^m • tupleCup (affineIntervalLift u) (affineIntervalCoordinate F V)

/-- Its coboundary is the actual suspension, without any relative Thom axiom. -/
theorem affineIntervalRelativePrimitive_boundary {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (hu : tupleCoboundary F V m u=0) :
    tupleCoboundary F (V×Fin 2) m (affineIntervalRelativePrimitive u)=
      affineIntervalSuspension u := by
  funext c
  have h := tupleCup_leibniz_apply (affineIntervalLift u) (affineIntervalCoordinate F V) c
  rw [affineIntervalLift_closed u hu] at h
  simp only [Pi.zero_apply,zero_mul,zero_add,Nat.add_zero] at h
  unfold affineIntervalRelativePrimitive
  rw [map_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [h,affineIntervalCoordinate_boundary]
  have hs : (-1:F)^m*(-1:F)^m=1 := by
    rw [←pow_two,←pow_mul,Nat.mul_comm m 2,pow_mul]
    norm_num
  simp only [mul_assoc]
  rw [←mul_assoc,hs,one_mul]
  simp only [affineIntervalSuspension,affineIntervalLift,tupleSegment,Nat.zero_add,Nat.add_zero]
  rfl

/-- The suspension vanishes on both endpoint subcomplexes. -/
theorem affineIntervalSuspension_endpoint {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (c : Fin (m+2)→V) (b : Fin 2) :
    affineIntervalSuspension u (fun i => (c i,b))=0 := by
  simp [affineIntervalSuspension]

/-- The primitive's two endpoint restrictions are exactly zero and the
original cochain with the standard boundary-orientation sign. -/
theorem affineIntervalRelativePrimitive_endpoint {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (c : Fin (m+1)→V) (b : Fin 2) :
    affineIntervalRelativePrimitive u (fun i => (c i,b))=(-1:F)^m*u c*(b.val:F) := by
  simp [affineIntervalRelativePrimitive,tupleCup,affineIntervalLift,affineIntervalCoordinate,tupleSegment,mul_assoc]

end AsymptoticSierksma
