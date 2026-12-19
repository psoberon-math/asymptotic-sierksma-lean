module
public import AsymptoticSierksma.TupleCarryCochains
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Cochains on arbitrary ordered vertex tuples, allowing repetitions. -/
abbrev TupleCochain (F V : Type*) (q : ℕ) := (Fin (q+1) → V) → F

/-- The genuine alternating deletion differential. -/
def tupleCoboundary (F V : Type*) [Field F] (q : ℕ) :
    TupleCochain F V q →ₗ[F] TupleCochain F V (q+1) where
  toFun u c := ∑ i : Fin (q+2), (-1:F)^i.val * u (fun j => c (i.succAbove j))
  map_add' u v := by funext c; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t u := by funext c; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

/-- The actual Alexander--Whitney product of arbitrary tuple cochains. -/
def tupleCup {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s) : TupleCochain F V (r+s) :=
  fun c => u (tupleSegment c 0 r (by omega))*v (tupleSegment c r s le_rfl)

/-- Tuple differential squares to zero, without distinctness assumptions. -/
theorem tupleCoboundary_squared (F V : Type*) [Field F] (q : ℕ)
    (u : TupleCochain F V q) : tupleCoboundary F V (q+1) (tupleCoboundary F V q u)=0 := by
  funext c
  let lift (σ : OrderedJoinFace (q+2) q ℤ) : F := u (fun i => c (σ.positions i))
  have h := joinCoboundaryRaw_squared lift (OrderedJoinFace.top (fun _ => (0:ℤ)))
  simpa only [tupleCoboundary,LinearMap.coe_mk,AddHom.coe_mk,joinCoboundaryRaw,lift,
    OrderedJoinFace.delete,OrderedJoinFace.top,RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,
    OrderIso.refl_apply,Fin.succAboveOrderEmb_apply,Pi.zero_apply] using h

/-- The full signed AW Leibniz identity on arbitrary tuples. -/
theorem tupleCup_leibniz_apply {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s) (c : Fin (r+s+2) → V) :
    tupleCoboundary F V (r+s) (tupleCup u v) c =
      tupleCoboundary F V r u (tupleSegment c 0 (r+1) (by omega)) *
        v (tupleSegment c (r+1) s (by omega)) +
      (-1:F)^r * u (tupleSegment c 0 r (by omega)) *
        tupleCoboundary F V s v (tupleSegment c r (s+1) (by omega)) := by
  let ul (σ : OrderedJoinFace (r+s+1) r ℤ) : F := u (fun i => c (σ.positions i))
  let vl (σ : OrderedJoinFace (r+s+1) s ℤ) : F := v (fun i => c (σ.positions i))
  have h := orderedCupRaw_leibniz ul vl (OrderedJoinFace.top (fun _ => (0:ℤ)))
  exact h


/-- Products of tuple cocycles are actual cocycles. -/
theorem tupleCup_closed {F V : Type*} [Field F] {r s : ℕ}
    (u : TupleCochain F V r) (v : TupleCochain F V s)
    (hu : tupleCoboundary F V r u=0) (hv : tupleCoboundary F V s v=0) :
    tupleCoboundary F V (r+s) (tupleCup u v)=0 := by
  funext c
  rw [tupleCup_leibniz_apply,hu,hv]
  simp

end AsymptoticSierksma
