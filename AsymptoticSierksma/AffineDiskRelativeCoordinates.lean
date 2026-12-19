module
public import AsymptoticSierksma.RelativeCupProduct
public import AsymptoticSierksma.UniformTupleCupProduct
public import AsymptoticSierksma.AffineDiskCubeOrientation
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- A single relative factor kills the entire finite transgression: the
correction at that factor is zero, and either side's cocycle is zero there.
No vanishing condition is imposed on any other factor. -/
theorem uniformTupleCupPrimitive_zero_of_factor (e n : ℕ)
    (u v : Fin (n+1)→TupleCochain F V (e+1))
    (a : Fin (n+1)→TupleCochain F V e) (j : Fin (n+1)) (S:Set V)
    (hu : ∀c,(∀i,c i∈S)→u j c=0)
    (hv : ∀c,(∀i,c i∈S)→v j c=0)
    (ha : ∀c,(∀i,c i∈S)→a j c=0)
    (c : Fin ((e+1)*n+e+1)→V) (hc : ∀i,c i∈S) :
    uniformTupleCupPrimitive e n u v a c=0 := by
  induction n with
  | zero =>
    have hj : j=0 := by apply Fin.ext;have := j.isLt;omega
    subst j
    exact ha (tupleSegment c 0 e (by simp)) (fun i=>hc _)
  | succ n ih =>
    rw [uniformTupleCupPrimitive]
    cases j using Fin.cases with
    | zero =>
      rw [ha (tupleSegment c 0 e (by simp only [Nat.mul_succ];omega)) (fun i=>hc _),
        hv (tupleSegment c 0 (e+1) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _)]
      simp
    | succ j =>
      rw [uniformTupleCup_zero_of_factor e (n+1) (fun i=>u i.succ) j S hu
        (tupleSegment c e ((e+1)*(n+1)) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _),
        ih (fun i=>u i.succ) (fun i=>v i.succ) (fun i=>a i.succ) j hu hv ha
          (tupleSegment c (e+1) ((e+1)*n+e) (by simp only [Nat.mul_succ];omega)) (fun i=>hc _)]
      simp

/-- The mixed-degree two-factor comparison remains relative whenever the
second factor and its correction both vanish on the boundary. This combines
arbitrary moving-character cocycles with the fixed-direction disk factor. -/
theorem tupleCupPrimitive_zero_on_right {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) (S:Set V)
    (hb : ∀c,(∀i,c i∈S)→b c=0) (hv : ∀c,(∀i,c i∈S)→v c=0)
    (c : Fin (r+s+2)→V) (hc : ∀i,c i∈S) : tupleCupPrimitive a u' b v c=0 := by
  rw [tupleCupPrimitive,hv (tupleSegment c r (s+1) (by omega)) (fun i=>hc _),
    hb (tupleSegment c (r+1) s (by omega)) (fun i=>hc _)]
  simp

/-- Ordinary field-valued coordinate zero-cochain. -/
def affineCoordinateVertex (b:V→F) : TupleCochain F V 0 := fun c=>b (c 0)

/-- Its actual oriented edge coboundary, valid in every characteristic. -/
def affineCoordinateEdge (b:V→F) : TupleCochain F V 1 := fun c=>b (c 1)-b (c 0)

theorem affineCoordinateVertex_boundary (b:V→F) :
    tupleCoboundary F V 0 (affineCoordinateVertex b)=affineCoordinateEdge b := by
  funext c
  simp [tupleCoboundary,affineCoordinateVertex,affineCoordinateEdge,Fin.sum_univ_succ,Fin.succAbove,sub_eq_add_neg]

theorem affineCoordinateEdge_closed (b:V→F) :
    tupleCoboundary F V 1 (affineCoordinateEdge b)=0 := by
  rw [←affineCoordinateVertex_boundary]
  exact tupleCoboundary_squared F V 0 _

/-- The coordinate correction compares the same coordinate at the two ends
of the homotopy, without introducing any division or orientation hypothesis. -/
def affineCoordinateCorrection (b b':V→F) : TupleCochain F V 0 :=
  affineCoordinateVertex b-affineCoordinateVertex b'

theorem affineCoordinateCorrection_boundary (b b':V→F) :
    tupleCoboundary F V 0 (affineCoordinateCorrection b b')=
      affineCoordinateEdge b-affineCoordinateEdge b' := by
  rw [affineCoordinateCorrection,map_sub,affineCoordinateVertex_boundary,affineCoordinateVertex_boundary]

/-- Literal ordered coordinate cup. -/
def affineCoordinateCup (q:ℕ) (b:Fin q→V→F) : TupleCochain F V q :=
  fun c=>∏i:Fin q,(b i (c i.succ)-b i (c i.castSucc))

theorem uniformTupleCup_affineCoordinates (q:ℕ) (b:Fin q→V→F)
    (c:Fin ((0+1)*q+1)→V) :
    uniformTupleCup 0 q (fun i=>affineCoordinateEdge (b i)) c=
      affineCoordinateCup q b (fun j=>c ⟨j.val,by simpa using j.isLt⟩) := by
  rw [uniformTupleCup_eq_prod]
  unfold affineCoordinateCup affineCoordinateEdge
  apply Finset.prod_congr rfl
  intro i hi
  congr 1 <;> apply congrArg (b i) <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

/-- The canonical cube coordinate cup is exactly the previously checked
signed fundamental-chain orientation cochain. -/
theorem affineCoordinateCup_cube (q:ℕ) :
    affineCoordinateCup (F:=F) q (fun i (v:Fin q→F)=>v i)=affineCubeCoordinateCup q := rfl

/-- Explicit finite ordered transgression for q=n+1 coordinate factors.
The displayed degree simplifies to n; the raw form retains the exact shared
uniform-tuple API and avoids any implicit dimension transport. -/
def affineCoordinateTransgression (n:ℕ) (b b':Fin (n+1)→V→F) :
    TupleCochain F V ((0+1)*n+0) :=
  uniformTupleCupPrimitive 0 n (fun i=>affineCoordinateEdge (b i))
    (fun i=>affineCoordinateEdge (b' i)) (fun i=>affineCoordinateCorrection (b i) (b' i))

/-- The genuine alternating boundary equals the two actual coordinate cups. -/
theorem affineCoordinateTransgression_boundary (n:ℕ) (b b':Fin (n+1)→V→F)
    (c:Fin ((0+1)*n+0+2)→V) :
    tupleCoboundary F V ((0+1)*n+0) (affineCoordinateTransgression n b b') c =
      uniformTupleCup 0 (n+1) (fun i=>affineCoordinateEdge (b i))
        (tupleSegment c 0 ((0+1)*(n+1)) (by omega)) -
      uniformTupleCup 0 (n+1) (fun i=>affineCoordinateEdge (b' i))
        (tupleSegment c 0 ((0+1)*(n+1)) (by omega)) :=
  uniformTupleCupPrimitive_coboundary 0 n _ _ _
    (fun i=>affineCoordinateCorrection_boundary (b i) (b' i))
    (fun i=>affineCoordinateEdge_closed (b i)) (fun i=>affineCoordinateEdge_closed (b' i)) c

/-- On a cube boundary face, one coordinate has the same constant endpoint
value under both coordinate systems. Its correction and both edges vanish,
forcing the complete transgression to vanish on that face. The other
coordinates are unrestricted. This works for endpoint value zero or one. -/
theorem affineCoordinateTransgression_relative_face (n:ℕ) (b b':Fin (n+1)→V→F)
    (j:Fin (n+1)) (S:Set V) (value:F)
    (hb : ∀v∈S,b j v=value) (hb' : ∀v∈S,b' j v=value)
    (c:Fin ((0+1)*n+0+1)→V) (hc:∀i,c i∈S) :
    affineCoordinateTransgression n b b' c=0 := by
  apply uniformTupleCupPrimitive_zero_of_factor 0 n _ _ _ j S _ _ _ c hc
  · intro t ht
    simp [affineCoordinateEdge,hb _ (ht 0),hb _ (ht 1)]
  · intro t ht
    simp [affineCoordinateEdge,hb' _ (ht 0),hb' _ (ht 1)]
  · intro t ht
    simp [affineCoordinateCorrection,affineCoordinateVertex,hb _ (ht 0),hb' _ (ht 0)]

/-- The reference coordinate cup itself vanishes on the same boundary face. -/
theorem affineCoordinateCup_relative_face (q:ℕ) (b:Fin q→V→F) (j:Fin q)
    (S:Set V) (value:F) (hb:∀v∈S,b j v=value) (c:Fin (q+1)→V) (hc:∀i,c i∈S) :
    affineCoordinateCup q b c=0 := by
  unfold affineCoordinateCup
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hb _ (hc _),hb _ (hc _),sub_self])

end AsymptoticSierksma
