module
public import AsymptoticSierksma.AffineDiskFixedCochains
@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

/-- The actual fixed-coordinate label: negative is one and nonnegative is
zero. No local or equivariant choice is used. -/
def affineFixedTargetLabel (j : J×F) (z : AffinePartialTarget (2*a+1) k F J) : Bool :=
  decide (z.val (Sum.inr j.2) j.1<0)

theorem affineFixedTargetLabel_of_mem (j : J×F) (z : AffinePartialTarget (2*a+1) k F J)
    (s : Bool) (hs : z∈affineFixedSignOpen a k F J j s) :
    affineFixedTargetLabel a k F J j z=s := by
  cases s
  · have h : 0<z.val (Sum.inr j.2) j.1 := hs
    simp [affineFixedTargetLabel,not_lt_of_ge h.le]
  · have h : z.val (Sum.inr j.2) j.1<0 := hs
    simp [affineFixedTargetLabel,h]

/-- Fixed labels are exactly invariant under the actual partial group action. -/
@[simp] theorem affineFixedTargetLabel_translate (j : J×F)
    (t : Fin k→ZMod (2*a+1)) (z : AffinePartialTarget (2*a+1) k F J) :
    affineFixedTargetLabel a k F J j (affinePartialTranslate (2*a+1) k F J t z)=
      affineFixedTargetLabel a k F J j z := rfl

/-- At the outer inward cube face, the actual target label equals the
literal endpoint value, with no cohomological or relative premise. -/
theorem affineFixedTargetLabel_of_inward (j : J×F) (s : Bool)
    (z : AffinePartialTarget (2*a+1) k F J) (κ : ℝ) (hκ : 0<κ)
    (hz : z.val (Sum.inr j.2) j.1=if s then -κ else κ) :
    affineFixedTargetLabel a k F J j z=s :=
  affineFixedTargetLabel_of_mem a k F J j z s
    (affineFixedSignOpen_of_inward_coordinate a k F J j s z κ hκ hz)

variable {𝕜 V : Type*} [Field 𝕜]

theorem affineCoordinateCup_invariant {G : Type*} [Group G] [MulAction G V]
    (q : ℕ) (b : Fin q→V→𝕜) (hb : ∀(g:G) i v,b i (g • v)=b i v) :
    TupleInvariant G (affineCoordinateCup q b) := by
  intro g c
  simp only [affineCoordinateCup,hb]

theorem affineFixedPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (n : ℕ) (b b' : Fin (n+1)→V→𝕜)
    (hb : ∀(g:G) i v,b i (g • v)=b i v) (hb' : ∀(g:G) i v,b' i (g • v)=b' i v) :
    TupleInvariant G (affineFixedPrimitive n b b') := by
  have h := uniformTupleCupPrimitive_invariant (G:=G) 0 n
    (fun i=>affineCoordinateEdge (b i)) (fun i=>affineCoordinateEdge (b' i))
    (fun i=>affineCoordinateCorrection (b i) (b' i))
    (by intro i g c; simp only [affineCoordinateEdge,hb])
    (by intro i g c; simp only [affineCoordinateEdge,hb'])
    (by intro i g c; simp [affineCoordinateCorrection,affineCoordinateVertex,hb,hb'])
  intro g c
  exact h g (fun i=>c ⟨i.val,by omega⟩)

/-- Fixed local primitives built from the actual target map. -/
def affineFixedTargetPrimitive (n : ℕ) (index : Fin (n+1)→J×F)
    (b : Fin (n+1)→V→𝕜) (A : V→AffinePartialTarget (2*a+1) k F J) :
    TupleCochain 𝕜 V n :=
  affineFixedPrimitive n b (fun i v=>affineFixedSignValue
    (affineFixedTargetLabel a k F J (index i) (A v)))

/-- A whole simplex in a literal fixed-sign target chart satisfies the
local primitive equation. These are exactly the fixed cells of the actual
finite open cover. -/
theorem affineFixedTargetPrimitive_boundary_on_chart (n : ℕ) (index : Fin (n+1)→J×F)
    (b : Fin (n+1)→V→𝕜) (A : V→AffinePartialTarget (2*a+1) k F J)
    (j : Fin (n+1)) (s : Bool) (c : Fin (n+2)→V)
    (hc : ∀i,A (c i)∈affineFixedSignOpen a k F J (index j) s) :
    tupleCoboundary 𝕜 V n (affineFixedTargetPrimitive a k F J n index b A) c=
      affineCoordinateCup (n+1) b c := by
  apply affineFixedPrimitive_boundary_on_chart a k F J n index b
    (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)) j (A (c 0)) c
  intro i
  rw [affineFixedTargetLabel_of_mem a k F J _ _ s (hc i)]
  exact hc 0

/-- The actual fixed-target primitive is relative on each inward cube face.
The hypotheses are only literal reference labels and target coordinates. -/
theorem affineFixedTargetPrimitive_relative_face (n : ℕ) (index : Fin (n+1)→J×F)
    (b : Fin (n+1)→V→𝕜) (A : V→AffinePartialTarget (2*a+1) k F J)
    (j : Fin (n+1)) (S : Set V) (s : Bool)
    (hb : ∀v∈S,b j v=affineFixedSignValue s)
    (hA : ∀v∈S,∃κ:ℝ,0<κ ∧
      (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ)
    (c : Fin (n+1)→V) (hc : ∀i,c i∈S) :
    affineFixedTargetPrimitive a k F J n index b A c=0 := by
  apply affineFixedPrimitive_relative_face n b _ j S (affineFixedSignValue s) hb _ c hc
  intro v hv
  obtain ⟨κ,hκ,hv⟩ := hA v hv
  rw [affineFixedTargetLabel_of_inward a k F J (index j) s (A v) κ hκ hv]

/-- The equivalent relative condition expressed directly by the strict
target sign, allowing arbitrary nonzero magnitudes on a boundary face. -/
theorem affineFixedTargetPrimitive_relative_face_of_chart (n : ℕ)
    (index : Fin (n+1)→J×F) (b : Fin (n+1)→V→𝕜)
    (A : V→AffinePartialTarget (2*a+1) k F J) (j : Fin (n+1)) (S : Set V) (s : Bool)
    (hb : ∀v∈S,b j v=affineFixedSignValue s)
    (hA : ∀v∈S,A v∈affineFixedSignOpen a k F J (index j) s)
    (c : Fin (n+1)→V) (hc : ∀i,c i∈S) :
    affineFixedTargetPrimitive a k F J n index b A c=0 := by
  apply affineFixedPrimitive_relative_face n b _ j S (affineFixedSignValue s) hb _ c hc
  intro v hv
  rw [affineFixedTargetLabel_of_mem a k F J (index j) (A v) s (hA v hv)]

/-- Equivariance of the actual target map yields a genuinely invariant
fixed primitive, because every fixed coordinate is unchanged by the action. -/
theorem affineFixedTargetPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (n : ℕ) (index : Fin (n+1)→J×F) (b : Fin (n+1)→V→𝕜)
    (A : V→AffinePartialTarget (2*a+1) k F J) (shift : G→Fin k→ZMod (2*a+1))
    (hb : ∀(g:G) i v,b i (g • v)=b i v)
    (hA : ∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v)) :
    TupleInvariant G (affineFixedTargetPrimitive a k F J n index b A) := by
  apply affineFixedPrimitive_invariant n b _ hb
  intro g i v
  rw [hA,affineFixedTargetLabel_translate]

theorem affineFixedChartComplex_smul {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (n : ℕ) (index : Fin (n+1)→J×F) (label : Fin (n+1)→V→Bool)
    (hlabel : ∀(g:G) i v,label i (g • v)=label i v)
    (g : G) (s : Finset V) (hs : s∈affineFixedChartComplex a k F J n index label) :
    g • s∈affineFixedChartComplex a k F J n index label := by
  obtain ⟨hs,j,z,hz⟩ := hs
  refine ⟨?_,j,z,?_⟩
  · simpa only [Finset.smul_finset_def] using hs.image (fun v=>g • v)
  · intro v hv
    rw [Finset.smul_finset_def,Finset.mem_image] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    rw [hlabel]
    exact hz w hw

end AsymptoticSierksma
