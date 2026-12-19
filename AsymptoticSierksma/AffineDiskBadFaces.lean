module
public import AsymptoticSierksma.AffineDiskCochainCount
public import AsymptoticSierksma.OrderedJoinListBridge

/-! The actual bad subcomplex on the cyclic input join. Its top cells have
no compatible successful original partition; its lower skeleton is retained. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- A successful output partition along some staircase, with the exact
moving-color shift equations and bounded blocks of original labels. -/
def AffineDiskGoodWord {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (w:Fin (m+1)→ZMod p) : Prop :=
  ∃(o:AffineDiskStepOrder n m) (part:Fin (n+1)→Fin r) (assignment:ZMod p ↪ Fin r),
    SuccessfulColoring (Fin (n+1)) (Fin r) f part ∧ ColoringBlocksBounded (d+1) part ∧
      AffineDiskShiftCompatible w o part assignment t

/-- Changing the root color only renames the chosen moving colors. -/
theorem affineDiskGoodWord_translate {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (w:Fin (m+1)→ZMod p) (g:ZMod p) :
    AffineDiskGoodWord (r:=r) d f t (fun i=>w i+g) ↔ AffineDiskGoodWord (r:=r) d f t w := by
  have forward (v:Fin (m+1)→ZMod p) (g:ZMod p)
      (h:AffineDiskGoodWord (r:=r) d f t v) :
      AffineDiskGoodWord (r:=r) d f t (fun i=>v i+g) := by
    obtain ⟨o,part,assignment,hs,hb,hc⟩ := h
    refine ⟨o,part,(Equiv.addRight (-g)).toEmbedding.trans assignment,hs,hb,?_⟩
    intro j c hj
    change part j=assignment (c+ -g) at hj
    have he := hc j (c-g) (by simpa only [sub_eq_add_neg] using hj)
    rw [he]
    ring
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using forward (fun i=>w i+g) (-g) h
  · exact forward w g

/-- Actual bad ordered cells: all lower cells, and precisely the top cells
without a compatible successful output partition. -/
def affineDiskBadFace {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m q (ZMod p)) : Prop :=
  ∀h:q=m,¬AffineDiskGoodWord (r:=r) d f t (σ.castDegree h).colors

@[simp] theorem affineDiskBadFace_top {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (σ:OrderedJoinFace m m (ZMod p)) :
    affineDiskBadFace (r:=r) d f t m σ ↔ ¬AffineDiskGoodWord (r:=r) d f t σ.colors := by
  simp [affineDiskBadFace,OrderedJoinFace.castDegree]

theorem OrderedJoinFace.degree_le_ambient {N q:ℕ} {H:Type*} (σ:OrderedJoinFace N q H) : q≤N := by
  have h := Fintype.card_le_of_injective σ.positions σ.positions.injective
  simp only [Fintype.card_fin] at h
  omega

theorem affineDiskBadFace_lower {n m r p q : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (σ:OrderedJoinFace m q (ZMod p)) (hq:q<m) : affineDiskBadFace (r:=r) d f t q σ := by
  intro h
  omega

/-- The bad faces are genuinely downward closed. -/
theorem affineDiskBadFace_delete {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m (q+1) (ZMod p)) (i:Fin (q+2))
    (_h:affineDiskBadFace (r:=r) d f t (q+1) σ) :
    affineDiskBadFace (r:=r) d f t q (σ.delete i) :=
  affineDiskBadFace_lower d f t _ (by have := σ.degree_le_ambient;omega)

/-- The bad faces are invariant under the genuine simultaneous cyclic action. -/
theorem affineDiskBadFace_translate {n m r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p)
    (q:ℕ) (σ:OrderedJoinFace m q (ZMod p)) (g:ZMod p) :
    affineDiskBadFace (r:=r) d f t q (σ.translate g) ↔ affineDiskBadFace (r:=r) d f t q σ := by
  by_cases h:q=m
  · subst q
    simp only [affineDiskBadFace_top,OrderedJoinFace.translate,affineDiskGoodWord_translate]
  · constructor <;> intro _ he <;> exact (h he).elim

/-- An actual invariant list primitive on the bad faces gives a genuine
quotient cochain supported only on successful compatible output partitions. -/
theorem affineDisk_supported_cochain_of_bad_primitive {n m r p : ℕ} [Fact p.Prime]
    (hm:0<m) (d:ℕ) {D:Type*} (f:RealSimplex (Fin (n+1))→D)
    (t:Fin (n+1)→ZMod p) (reference:OrderedJoinCochain (ZMod p) (ZMod p) m m)
    (φ:List (Fin (m+1)×ZMod p)→ZMod p)
    (hinv:∀σ:OrderedJoinFace m (m-1) (ZMod p),∀g,φ (σ.translate g).vertexWord=φ σ.vertexWord)
    (hprimitive:∀σ:OrderedJoinFace m m (ZMod p),affineDiskBadFace (r:=r) d f t m σ→
      reference σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    ∃(u:OrderedJoinCochain (ZMod p) (ZMod p) m m)
      (v:OrderedJoinCochain (ZMod p) (ZMod p) m (m-1)),
      u=reference-topCoboundary (ZMod p) (ZMod p) m hm v ∧
      ∀w:Fin (m+1)→ZMod p,u (OrderedJoinFace.top w)≠0→AffineDiskGoodWord (r:=r) d f t w := by
  let v:OrderedJoinCochain (ZMod p) (ZMod p) m (m-1) := ⟨fun σ=>φ σ.vertexWord,hinv⟩
  refine ⟨reference-topCoboundary (ZMod p) (ZMod p) m hm v,v,rfl,?_⟩
  intro w hw
  by_contra hb
  have hp := hprimitive (OrderedJoinFace.top w) (affineDiskBadFace_top d f t _ |>.mpr hb)
  have he : topCoboundary (ZMod p) (ZMod p) m hm v (OrderedJoinFace.top w)=
      evalListCochain φ (orderedListBoundaryWord (OrderedJoinFace.top w).vertexWord) := by
    cases m with
    | zero => omega
    | succ m =>
      change joinCoboundaryRaw (ZMod p) (ZMod p) (fun σ=>φ σ.vertexWord) (OrderedJoinFace.top w)=_
      exact joinCoboundaryRaw_eq_listBoundary φ _
  change reference (OrderedJoinFace.top w)-topCoboundary (ZMod p) (ZMod p) m hm v (OrderedJoinFace.top w)≠0 at hw
  exact hw (by rw [he,hp,sub_self])

/-- Equality of displayed input dimensions changes neither the actual
staircase nor any compatibility equation. -/
theorem affineDiskGoodWord_cast {n a b r p : ℕ} [NeZero p] (d:ℕ) {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (h:a=b)
    (w:Fin (a+1)→ZMod p) :
    AffineDiskGoodWord (r:=r) d f t w ↔ AffineDiskGoodWord (r:=r) d f t
      (fun i:Fin (b+1)=>w (i.cast (congrArg (fun j=>j+1) h.symm))) := by
  subst b
  rfl

theorem finCons_cast {a b:ℕ} {C:Type*} (h:a=b) (c:C) (w:Fin a→C) :
    (fun i:Fin (b+1)=>Fin.cons (α:=fun _=>C) c w (i.cast (congrArg (fun j=>j+1) h.symm)))=
      Fin.cons (α:=fun _=>C) c (fun i:Fin b=>w (i.cast h.symm)) := by
  subst b
  rfl

end AsymptoticSierksma
