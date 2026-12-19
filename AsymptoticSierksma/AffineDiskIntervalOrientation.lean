module
public import AsymptoticSierksma.ListCochainChains
public import AsymptoticSierksma.TupleCochains
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The j-th actual staircase simplex of a simplex times [0,1]. -/
def affineIntervalPrismVertex {V : Type*} {m : ℕ} (x : Fin (m+1)→V)
    (j : Fin (m+1)) (t : Fin (m+2)) : V×Fin 2 :=
  if h : t.val≤j.val then (x ⟨t.val,by omega⟩,0)
  else (x ⟨t.val-1,by omega⟩,1)

/-- Cup with the coboundary of the literal interval coordinate. -/
def affineIntervalSuspension {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) : TupleCochain F (V×Fin 2) (m+1) :=
  fun v => u (fun i => (v i.castSucc).1) *
    ((v (Fin.last (m+1))).2.val-(v (Fin.last m).castSucc).2.val : F)

/-- The signed actual staircase chain of a simplex times the oriented unit interval. -/
def affineIntervalPrismChain {V : Type*} {m : ℕ} (x : Fin (m+1)→V) :
    OrderedListChain (V×Fin 2) :=
  ∑j : Fin (m+1),(-1:ℤ)^(m-j.val) •
    Finsupp.single (List.ofFn (affineIntervalPrismVertex x j)) 1

theorem affineIntervalSuspension_simplex {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (x : Fin (m+1)→V) (j : Fin (m+1)) :
    affineIntervalSuspension u (affineIntervalPrismVertex x j)=
      if j=Fin.last m then u x else 0 := by
  classical
  by_cases h : j=Fin.last m
  · subst j
    have he : (fun i : Fin (m+1) => (affineIntervalPrismVertex x (Fin.last m) i.castSucc).1)=x := by
      funext i
      simp [affineIntervalPrismVertex,show i.val≤m by omega]
    unfold affineIntervalSuspension
    rw [he]
    simp [affineIntervalPrismVertex]
  · have hj : j.val<m := by
      have hn : j.val≠m := by intro he;apply h;exact Fin.ext he
      omega
    simp [affineIntervalSuspension,affineIntervalPrismVertex,h,
      show ¬m≤j.val by omega,show ¬m+1≤j.val by omega]

/-- An exact suspension/slant identity: integrating the coordinate-coboundary
cup over the actual signed interval product recovers the original cochain. -/
theorem affineIntervalPrismChain_suspension {F V : Type*} [Field F] {m : ℕ}
    (u : TupleCochain F V m) (x : Fin (m+1)→V) :
    evalListCochain (tupleListCochain (m+2) (affineIntervalSuspension u))
      (affineIntervalPrismChain x)=u x := by
  classical
  simp only [affineIntervalPrismChain,map_sum,map_smul,evalListCochain_single,
    one_smul,tupleListCochain_ofFn,affineIntervalSuspension_simplex]
  simp

end AsymptoticSierksma
