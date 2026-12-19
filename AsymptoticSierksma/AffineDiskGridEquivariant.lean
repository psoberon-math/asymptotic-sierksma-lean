module
public import AsymptoticSierksma.AffineDiskGridBadComplex
public import AsymptoticSierksma.AffineDiskGridAction
public import AsymptoticSierksma.EquivariantRefinement

/-! The actual finite bad-grid complex with its cyclic action. Freeness is
proved even for unused stage-zero vertices, then for every refined face and
vertex. Empty bad complexes are characterized explicitly. -/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
attribute [local instance] Classical.propDecidable

/-- Applying a map to the horizontal vertices preserves actual grid staircases. -/
theorem GridPrismTuple_map {V W:Type*} {L m q:ℕ} {x:Fin (m+1)→V}
    {w:Fin (m+q+1)→affineGridCubeSlots L V q} (hw:GridPrismTuple L x q w) (f:V→W) :
    GridPrismTuple L (f∘x) q (affineGridCubeMap L f q∘w) := by
  induction q with
  | zero => subst w;rfl
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    refine ⟨affineGridCubeMap L f q∘u,ih hu,a,j,?_⟩
    funext i
    by_cases hi:i.val≤j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_left hi,
        affineGridCubeMap,Prod.map_apply,id_eq]
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_right hi,
        affineGridCubeMap,Prod.map_apply,id_eq]

/-- Every bad grid face remains bad after simultaneous color translation. -/
theorem affineGridBadComplex_smul {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ)
    (g:Multiplicative (ZMod p)) (s:Finset (affineGridCubeSlots L (Fin (m+1)×ZMod p) q))
    (hs:s∈affineGridBadComplex (r:=r) (d:=d) f t m L q) :
    g • s∈affineGridBadComplex (r:=r) (d:=d) f t m L q := by
  classical
  obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
  refine ⟨Finset.smul_finset_nonempty.mpr hs.1,fun i=>g.toAdd+u i,?_,
    affineGridCubeMap L (fun v:Fin (m+1)×ZMod p=>(v.1,g.toAdd+v.2)) q∘w,?_,?_⟩
  · simpa only [add_comm g.toAdd] using
      (not_congr (affineDiskGoodWord_translate (r:=r) d f t u g.toAdd)).mpr hu
  · exact GridPrismTuple_map hw (fun v:Fin (m+1)×ZMod p=>(v.1,g.toAdd+v.2))
  · intro v hv
    obtain ⟨v₀,hv₀,rfl⟩ := Finset.mem_smul_finset.mp hv
    obtain ⟨j,rfl⟩ := hsub v₀ hv₀
    exact ⟨j,rfl⟩

/-- Freeness on every actual bad-grid face. -/
theorem affineGridBadComplex_face_free {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ)
    (g:Multiplicative (ZMod p)) (s:Finset (affineGridCubeSlots L (Fin (m+1)×ZMod p) q))
    (hs:s∈affineGridBadComplex (r:=r) (d:=d) f t m L q) (hfix:g • s=s) : g=1 := by
  classical
  obtain ⟨u,hu,w,hw,hsub⟩ := hs.2
  apply affineGridCube_face_free_of_base_unique L q s hs.1 _ g hfix
  intro v hv z hz he
  obtain ⟨i,rfl⟩ := hsub v hv
  obtain ⟨j,rfl⟩ := hsub z hz
  obtain ⟨a,ha⟩ := GridPrismTuple_base_mem hw i
  obtain ⟨b,hb⟩ := GridPrismTuple_base_mem hw j
  rw [ha,hb] at he ⊢
  simp only at he
  rw [he]

/-- The base color action is free at every grid vertex, including vertices
which happen not to occur in any bad face. -/
theorem affineGridCube_vertex_free {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) (hv:g • v=v) : g=1 := by
  have h := congrArg (fun z=>(gridCubeBase L q z).2) hv
  simp only [gridCubeBase_smul] at h
  change g.toAdd=0
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Concrete equivariant finite geometry on the actual bad product complex. -/
def affineBadGridEquivariant {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) :
    EquivariantGeometricComplex (Multiplicative (ZMod p)) E where
  geometry := {
    Vertex := affineGridCubeSlots L (Fin (m+1)×ZMod p) q
    finiteVertex := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
    complex := affineGridBadComplex (r:=r) (d:=d) f t m L q
    point := A }
  decidableVertex := Classical.decEq _
  vertexAction := affineGridCubeColorAction L q _ _
  face_stable := affineGridBadComplex_smul f t m L q
  point_smul := hA

/-- All iterated faces have trivial stabilizer. -/
theorem affineBadGrid_iterate_face_free {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) (s:ℕ)
    (g:Multiplicative (ZMod p))
    (face:Finset ((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.Vertex)
    (hface:face∈((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.complex)
    (hfix:g • face=face) : g=1 :=
  (affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate_face_free
    (affineGridBadComplex_face_free f t m L q) s g face hface hfix

/-- All iterated vertices have trivial stabilizer; stage zero needs no
membership assumption, and later vertices are actual nonempty faces. -/
theorem affineBadGrid_iterate_vertex_free {n r p d:ℕ} [NeZero p] {D E:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction (Multiplicative (ZMod p)) E] [SMulCommClass (Multiplicative (ZMod p)) ℝ E]
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ)
    (A:affineGridCubeSlots L (Fin (m+1)×ZMod p) q→E)
    (hA:∀(g:Multiplicative (ZMod p)) v,A (g • v)=g • A v) (s:ℕ)
    (g:Multiplicative (ZMod p))
    (v:((affineBadGridEquivariant (r:=r) (d:=d) f t m L q A hA).iterate s).geometry.Vertex)
    (hfix:g • v=v) : g=1 := by
  cases s with
  | zero => exact affineGridCube_vertex_free L q g v hfix
  | succ s =>
    exact affineBadGrid_iterate_face_free f t m L q A hA s g v.val v.property
      (congrArg Subtype.val hfix)

/-- A positive grid length supplies at least one actual staircase over
any horizontal word. This is not inferred from a possibly cancelling chain. -/
theorem exists_GridPrismTuple {V:Type*} {m:ℕ} (L:ℕ) (hL:0<L)
    (x:Fin (m+1)→V) (q:ℕ) :
    ∃w:Fin (m+q+1)→affineGridCubeSlots L V q,GridPrismTuple L x q w := by
  induction q with
  | zero => exact ⟨x,rfl⟩
  | succ q ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨_,u,hu,⟨0,hL⟩,0,rfl⟩

/-- The generated bad complex is nonempty exactly when there is a bad word.
This separates the empty case before selecting any refinement fallback. -/
theorem affineGridBadComplex_nonempty_iff {n r p d:ℕ} [NeZero p] {D:Type*}
    (f:RealSimplex (Fin (n+1))→D) (t:Fin (n+1)→ZMod p) (m L q:ℕ) (hL:0<L) :
    Nonempty (BarycentricVertex (affineGridBadComplex (r:=r) (d:=d) f t m L q)) ↔
      ∃u:Fin (m+1)→ZMod p,¬AffineDiskGoodWord (r:=r) d f t u := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨u,hu,w,hw,hsub⟩ := s.property.2
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨w,hw⟩ := exists_GridPrismTuple L hL (fun i=>(i,u i)) q
    refine ⟨⟨{w 0},Finset.singleton_nonempty _,u,hu,w,hw,?_⟩⟩
    intro v hv
    have he:v=w 0 := Finset.mem_singleton.mp hv
    exact ⟨0,he.symm⟩

end AsymptoticSierksma
