module
public import AsymptoticSierksma.AffineDiskRelativeList
public import AsymptoticSierksma.AffineDiskCharacterTransport
public import AsymptoticSierksma.MixedRelativeCup
@[expose] public section
noncomputable section
namespace AsymptoticSierksma
variable {𝕜 V : Type*} [Field 𝕜]

/-- Degree transport uses the identical ordinal vertices. -/
def affineTupleDegreeTransport {q r : ℕ} (h : q=r)
    (u : TupleCochain 𝕜 V q) : TupleCochain 𝕜 V r :=
  fun c=>u (fun i=>c ⟨i.val,by omega⟩)

theorem affineTupleDegreeTransport_boundary {q r : ℕ} (h : q=r)
    (u : TupleCochain 𝕜 V q) (c : Fin (r+2)→V) :
    tupleCoboundary 𝕜 V r (affineTupleDegreeTransport h u) c=
      tupleCoboundary 𝕜 V q u (fun i=>c ⟨i.val,by omega⟩) := by
  subst r
  rfl

/-- The same explicit coordinate transgression with its degree simplified. -/
def affineFixedPrimitive (n : ℕ) (b b' : Fin (n+1)→V→𝕜) : TupleCochain 𝕜 V n :=
  affineTupleDegreeTransport (by omega) (affineCoordinateTransgression n b b')

theorem affineFixedPrimitive_boundary (n : ℕ) (b b' : Fin (n+1)→V→𝕜) :
    tupleCoboundary 𝕜 V n (affineFixedPrimitive n b b')=
      affineCoordinateCup (n+1) b-affineCoordinateCup (n+1) b' := by
  funext c
  rw [affineFixedPrimitive,affineTupleDegreeTransport_boundary,
    affineCoordinateTransgression_boundary,
    uniformTupleCup_affineCoordinates,uniformTupleCup_affineCoordinates]
  simp only [Pi.sub_apply]
  congr 2 <;> funext i <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

theorem affineFixedPrimitive_relative_face (n : ℕ) (b b' : Fin (n+1)→V→𝕜)
    (j : Fin (n+1)) (S : Set V) (value : 𝕜)
    (hb : ∀v∈S,b j v=value) (hb' : ∀v∈S,b' j v=value)
    (c : Fin (n+1)→V) (hc : ∀i,c i∈S) : affineFixedPrimitive n b b' c=0 :=
  affineCoordinateTransgression_relative_face n b b' j S value hb hb'
    (fun i=>c ⟨i.val,by omega⟩) (fun i=>hc _)

/-- Literal zero/one value of a fixed target-sign label. -/
def affineFixedSignValue (s : Bool) : 𝕜 := if s then 1 else 0

/-- A common point in the actual fixed-sign stars forces the corrected
edge to vanish. This is the concrete local degree-one geometric primitive. -/
theorem affineFixedSign_edge_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (j : J×F)
    (label : V→Bool) (z : AffinePartialTarget (2*a+1) k F J)
    (c : Fin 2→V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J j (label (c i))) :
    affineCoordinateEdge (fun v=>affineFixedSignValue (𝕜:=𝕜) (label v)) c=0 := by
  have h := affineFixedSignOpen_common_eq a k F J j (label (c 1)) (label (c 0)) z (hc 1) (hc 0)
  simp only [affineCoordinateEdge,h,sub_self]

/-- Any one fixed chart annihilates the full corrected coordinate product.
The common target point is actual chart data, not a vanishing assumption. -/
theorem affineFixedSign_cup_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→J×F)
    (label : Fin (n+1)→V→Bool) (j : Fin (n+1))
    (z : AffinePartialTarget (2*a+1) k F J) (c : Fin (n+2)→V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J (index j) (label j (c i))) :
    affineCoordinateCup (n+1) (fun i v=>affineFixedSignValue (𝕜:=𝕜) (label i v)) c=0 := by
  have hlabel : ∀i,label j (c i)=label j (c 0) := fun i=>
    affineFixedSignOpen_common_eq a k F J (index j) _ _ z (hc i) (hc 0)
  unfold affineCoordinateCup
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  dsimp only
  rw [hlabel j.succ,hlabel j.castSucc,sub_self]

/-- The concrete fixed-sign primitive has the reference coordinate product
as its boundary on every simplex lying in an actual fixed chart. -/
theorem affineFixedPrimitive_boundary_on_chart (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→J×F)
    (b : Fin (n+1)→V→𝕜) (label : Fin (n+1)→V→Bool) (j : Fin (n+1))
    (z : AffinePartialTarget (2*a+1) k F J) (c : Fin (n+2)→V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J (index j) (label j (c i))) :
    tupleCoboundary 𝕜 V n
      (affineFixedPrimitive n b (fun i v=>affineFixedSignValue (label i v))) c=
      affineCoordinateCup (n+1) b c := by
  rw [affineFixedPrimitive_boundary,Pi.sub_apply,
    affineFixedSign_cup_zero a k F J n index label j z c hc,sub_zero]

/-- The fixed part of the actual chart cover: a simplex belongs when all
its selected sign stars in some fixed direction share a target point. -/
def affineFixedChartComplex (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→J×F)
    (label : Fin (n+1)→V→Bool) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ j : Fin (n+1), ∃ z : AffinePartialTarget (2*a+1) k F J, ∀v∈s,
    z∈affineFixedSignOpen a k F J (index j) (label j v)}
  isRelLowerSet_faces := by
    rintro s ⟨hs,j,z,hz⟩
    refine ⟨hs,?_⟩
    intro t hts ht
    exact ⟨ht,j,z,fun v hv=>hz v (hts hv)⟩

/-- The constructed primitive solves the local equation on the full fixed
chart subcomplex, with no injectivity or local-boundary premise. -/
theorem affineFixedPrimitive_boundary_on_complex (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→J×F)
    (b : Fin (n+1)→V→𝕜) (label : Fin (n+1)→V→Bool) (c : Fin (n+2)→V)
    (hc : tupleCarrier c∈affineFixedChartComplex a k F J n index label) :
    tupleCoboundary 𝕜 V n
      (affineFixedPrimitive n b (fun i v=>affineFixedSignValue (label i v))) c=
      affineCoordinateCup (n+1) b c := by
  obtain ⟨_,j,z,hz⟩ := hc
  exact affineFixedPrimitive_boundary_on_chart a k F J n index b label j z c
    (fun i=>hz (c i) ((mem_tupleCarrier c _).mpr ⟨i,rfl⟩))

/-- The coordinate reference is an actual cocycle. -/
theorem affineCoordinateCup_closed (q : ℕ) (b : Fin q→V→𝕜) :
    tupleCoboundary 𝕜 V q (affineCoordinateCup q b)=0 := by
  have he : affineCoordinateCup q b=affineTupleDegreeTransport (by omega)
      (uniformTupleCup 0 q (fun i=>affineCoordinateEdge (b i))) := by
    funext c
    unfold affineTupleDegreeTransport
    rw [uniformTupleCup_affineCoordinates]
  rw [he]
  funext c
  rw [affineTupleDegreeTransport_boundary,
    uniformTupleCup_closed 0 q _ (fun i=>affineCoordinateEdge_closed (b i))]
  rfl

end AsymptoticSierksma
