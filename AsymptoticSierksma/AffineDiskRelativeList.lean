module
public import AsymptoticSierksma.AffineDiskRelativeCoordinates
public import AsymptoticSierksma.UniformListCupNaturality
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- A homogeneous tuple cochain that vanishes on a vertex set vanishes on
every actual list supported there, including lists of other lengths. -/
theorem tupleListCochain_zero_on_set {q : ℕ} (u : TupleCochain F V q) (S : Set V)
    (hu : ∀ c,(∀ i,c i∈S)→u c=0) (l : List V) (hl : ∀ v∈l,v∈S) :
    tupleListCochain (q+1) u l=0 := by
  unfold tupleListCochain
  split_ifs with h
  · apply hu
    intro i
    exact hl _ (List.get_mem _ _)
  · rfl

/-- The concrete coordinate transgression on the actual ordered-list chain
complex, extended by zero in the other degrees. -/
def affineCoordinateListTransgression (n : ℕ) (b b' : Fin (n+1)→V→F) : List V→F :=
  tupleListCochain ((0+1)*n+0+1) (affineCoordinateTransgression n b b')

/-- Coordinate naturality against the genuine signed list boundary, in
every degree and with repeated vertices allowed. -/
theorem affineCoordinateListTransgression_boundary (n : ℕ)
    (b b' : Fin (n+1)→V→F) (l : List V) :
    evalListCochain (affineCoordinateListTransgression n b b') (orderedListBoundaryWord l)=
      uniformListCup 0 (n+1) (fun i=>affineCoordinateEdge (b i)) l-
      uniformListCup 0 (n+1) (fun i=>affineCoordinateEdge (b' i)) l :=
  uniformListCupPrimitive_coboundary_all 0 n _ _ _
    (fun i=>affineCoordinateCorrection_boundary (b i) (b' i))
    (fun i=>affineCoordinateEdge_closed (b i))
    (fun i=>affineCoordinateEdge_closed (b' i)) l

/-- The list transgression is relative on each cube face separately. Thus
it vanishes on the full boundary subcomplex, whose simplices may lie on
different faces; no common boundary face for the whole chain is required. -/
theorem affineCoordinateListTransgression_relative_face (n : ℕ)
    (b b' : Fin (n+1)→V→F) (j : Fin (n+1)) (S : Set V) (value : F)
    (hb : ∀ v∈S,b j v=value) (hb' : ∀ v∈S,b' j v=value)
    (l : List V) (hl : ∀ v∈l,v∈S) :
    affineCoordinateListTransgression n b b' l=0 :=
  tupleListCochain_zero_on_set _ S
    (affineCoordinateTransgression_relative_face n b b' j S value hb hb') l hl

/-- Boundary-relative transgression as a statement on an arbitrary integral
chain. Each supported simplex can use its own face and endpoint. -/
theorem affineCoordinateListTransgression_relative_chain (n : ℕ)
    (b b' : Fin (n+1)→V→F) (c : OrderedListChain V)
    (hc : ∀ l∈c.support,∃ j : Fin (n+1),∃ value : F,
      ∀ v∈l,b j v=value ∧ b' j v=value) :
    evalListCochain (affineCoordinateListTransgression n b b') c=0 := by
  classical
  apply listChainMap_zero_of_supported _
    {l | ∃ j : Fin (n+1),∃ value : F,∀ v∈l,b j v=value ∧ b' j v=value} c hc
  intro l hl
  obtain ⟨j,value,hl⟩ := hl
  simp only [evalListCochain,Finsupp.linearCombination_single,one_smul]
  apply affineCoordinateListTransgression_relative_face n b b' j
    {v | b j v=value ∧ b' j v=value} value
  · exact fun _ hv=>hv.1
  · exact fun _ hv=>hv.2
  · exact hl

/-- Mixed moving-character and fixed-coordinate comparisons vanish on the
actual boundary lists whenever the fixed primitive and reference do. -/
theorem tupleCupPrimitive_list_zero_on_right {r s : ℕ}
    (a : TupleCochain F V r) (u' : TupleCochain F V (r+1))
    (b : TupleCochain F V s) (v : TupleCochain F V (s+1)) (S : Set V)
    (hb : ∀ c,(∀ i,c i∈S)→b c=0) (hv : ∀ c,(∀ i,c i∈S)→v c=0)
    (l : List V) (hl : ∀ w∈l,w∈S) :
    tupleListCochain (r+s+2) (tupleCupPrimitive a u' b v) l=0 :=
  tupleListCochain_zero_on_set _ S
    (tupleCupPrimitive_zero_on_right a u' b v S hb hv) l hl

end AsymptoticSierksma
