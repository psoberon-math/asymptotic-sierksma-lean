module
public import AsymptoticSierksma.ListCochainChains
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A monotone cube simplex: the coordinate σ(j) changes from zero to one
at step j. Vertices and coordinate values are literal, not degree symbols. -/
def affineCubeVertex {F : Type*} [Field F] {q : ℕ} (σ : Equiv.Perm (Fin q))
    (t : Fin (q+1)) (i : Fin q) : F := if (σ.symm i).val<t.val then 1 else 0

/-- The ordered cup of the q ordinary coordinate coboundaries. -/
def affineCubeCoordinateCup {F : Type*} [Field F] (q : ℕ)
    (v : Fin (q+1) → Fin q → F) : F :=
  ∏i : Fin q,(v i.succ i-v i.castSucc i)

theorem affineCubeVertex_edge {F : Type*} [Field F] {q : ℕ}
    (σ : Equiv.Perm (Fin q)) (j i : Fin q) :
    affineCubeVertex (F:=F) σ j.succ i-affineCubeVertex σ j.castSucc i =
      if σ j=i then 1 else 0 := by
  classical
  by_cases h : σ j=i
  · have hinv : σ.symm i=j := by rw [←h];simp
    simp [affineCubeVertex,hinv,h]
  · have hn : (σ.symm i).val≠j.val := by
      intro he
      apply h
      have hj : σ.symm i=j := Fin.ext he
      simpa using congrArg σ hj.symm
    by_cases hlt : (σ.symm i).val<j.val
    · have hlt' : (σ.symm i).val<j.val+1 := by omega
      simp [affineCubeVertex,h,hlt,hlt']
    · have hge : j.val+1≤(σ.symm i).val := by omega
      simp [affineCubeVertex,h,hlt,not_lt.mpr hge]

/-- Only the identity staircase contributes to the ordered coordinate cup. -/
theorem affineCubeCoordinateCup_simplex {F : Type*} [Field F] {q : ℕ}
    (σ : Equiv.Perm (Fin q)) :
    affineCubeCoordinateCup q (affineCubeVertex (F:=F) σ)=if σ=1 then 1 else 0 := by
  classical
  unfold affineCubeCoordinateCup
  simp_rw [affineCubeVertex_edge]
  by_cases h : σ=1
  · subst σ;simp
  · rw [if_neg h]
    have hex : ∃i,σ i≠i := by
      by_contra hn
      apply h
      apply Equiv.ext
      intro i
      exact Classical.not_not.mp (not_exists.mp hn i)
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The signed sum of all monotone q-cube simplices, as an actual integral
ordered-list chain. This includes the point disk when q=0. -/
def affineCubeFundamentalChain (F : Type*) [Field F] (q : ℕ) :
    OrderedListChain (Fin q→F) :=
  ∑σ : Equiv.Perm (Fin q),(σ.sign : ℤ) •
    Finsupp.single (List.ofFn (affineCubeVertex (F:=F) σ)) 1

/-- Concrete relative disk orientation evaluation: the coordinate cup on
the actual signed staircase chain is one in every field, in every dimension. -/
theorem affineCubeFundamentalChain_orientation (F : Type*) [Field F] (q : ℕ) :
    evalListCochain (tupleListCochain (q+1) (affineCubeCoordinateCup (F:=F) q))
      (affineCubeFundamentalChain F q)=1 := by
  classical
  simp only [affineCubeFundamentalChain,map_sum,map_smul,
    evalListCochain_single,one_smul,tupleListCochain_ofFn,affineCubeCoordinateCup_simplex]
  simp

end AsymptoticSierksma
