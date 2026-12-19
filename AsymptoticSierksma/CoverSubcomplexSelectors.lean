module

public import AsymptoticSierksma.EquivariantChoice
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section

/-!
# Invariant subcomplexes and total chart selectors

A combined finite open cover is converted to subcomplexes on the unchanged
ambient vertex type. Whole-carrier containment supplies allowed labels at
good vertices; labels elsewhere are unrestricted. Equivariant choice on the
free source then gives actual simplicial maps on each chart subcomplex.
-/

noncomputable section
namespace AsymptoticSierksma

/-- A vertex is good for a chart when its entire carrier fits inside one
member of that chart's finite target-star cover. -/
def coverVertexGood {J C V X : Type*} (carrier : V→Set X) (U : J→C→Set X)
    (j : J) (v : V) : Prop := ∃c,carrier v⊆U j c

/-- The chart subcomplex uses the same ambient vertices and exactly those
original faces all of whose vertices admit a chart-star label. -/
def coverSubcomplex {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→Set X) (U : J→C→Set X) (j : J) : PreAbstractSimplicialComplex V where
  faces := {s | s∈K ∧ ∀v∈s,coverVertexGood carrier U j v}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1,?_⟩
    intro t hts ht
    exact ⟨(K.isRelLowerSet_faces hs.1).2 hts ht,fun v hv=>hs.2 v (hts hv)⟩

@[simp] theorem mem_coverSubcomplex {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→Set X) (U : J→C→Set X) (j : J) (s : Finset V) :
    s∈coverSubcomplex K carrier U j ↔ s∈K ∧ ∀v∈s,coverVertexGood carrier U j v := Iff.rfl

/-- A combined-cover carrier bound implies that these subcomplexes cover
all original faces, not only their vertices. -/
theorem coverSubcomplex_covers {J C V X : Type*} (K : PreAbstractSimplicialComplex V)
    (carrier : V→Set X) (U : J→C→Set X)
    (hcover : ∀s∈K,∃j,∃c,∀v∈s,carrier v⊆U j c) :
    ∀s∈K,∃j,s∈coverSubcomplex K carrier U j := by
  intro s hs
  obtain ⟨j,c,hjc⟩ := hcover s hs
  exact ⟨j,hs,fun v hv=>⟨c,hjc v hv⟩⟩

section Action
variable {G J C V X : Type*} [Group G] [MulAction G V] [MulAction G C]
variable [DecidableEq V] [DecidableEq C]
variable (carrier : V→Set X) (U : J→C→Set X)
variable (htransport : ∀(j:J)(g:G)(v:V)(c:C),
  carrier v⊆U j c → carrier (g•v)⊆U j (g•c))
include htransport

omit [DecidableEq V] [DecidableEq C] in
theorem coverVertexGood_smul_iff (j : J) (g : G) (v : V) :
    coverVertexGood carrier U j (g•v) ↔ coverVertexGood carrier U j v := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨g⁻¹•c,?_⟩
    simpa only [inv_smul_smul] using htransport j g⁻¹ (g•v) c hc
  · rintro ⟨c,hc⟩
    exact ⟨g•c,htransport j g v c hc⟩

omit [DecidableEq C] in
theorem coverSubcomplex_stable (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G)(s:Finset V),s∈K→s.image (g•·)∈K)
    (j : J) (g : G) (s : Finset V) (hs : s∈coverSubcomplex K carrier U j) :
    s.image (g•·)∈coverSubcomplex K carrier U j := by
  classical
  refine ⟨hK g s hs.1,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact (coverVertexGood_smul_iff carrier U htransport j g w).mpr (hs.2 w hw)

/-- Total equivariant chart labels exist on a free source. Vertices outside
the chart subcomplex may carry arbitrary labels; labels on its vertices obey
the actual whole-carrier containment condition. -/
theorem exists_equivariant_cover_labels [Nonempty C]
    (hfree : ∀(g:G)(v:V),g•v=v→g=1) :
    ∃a:J→V→C,
      (∀j v,coverVertexGood carrier U j v→carrier v⊆U j (a j v)) ∧
      ∀j (g:G) v,a j (g•v)=g•a j v := by
  classical
  have hex (j:J) : ∃a:V→C,
      (∀v,coverVertexGood carrier U j v→carrier v⊆U j (a v)) ∧
      ∀(g:G) v,a (g•v)=g•a v := by
    apply exists_equivariant_choice hfree
      (fun v=>{c | coverVertexGood carrier U j v→carrier v⊆U j c})
    · intro v
      by_cases hv:coverVertexGood carrier U j v
      · obtain ⟨c,hc⟩ := hv
        exact ⟨c,fun _=>hc⟩
      · exact ⟨Classical.choice ‹Nonempty C›,fun h=>(hv h).elim⟩
    · intro g v c hc hgv
      exact htransport j g v c (hc ((coverVertexGood_smul_iff carrier U htransport j g v).mp hgv))
  choose a ha hequiv using hex
  exact ⟨a,ha,hequiv⟩

/-- Whole-carrier labels give genuine simplicial maps on the chart
subcomplexes. The only target hypothesis is its common-star face criterion. -/
theorem exists_equivariant_cover_simplicial_maps [Nonempty C]
    (hfree : ∀(g:G)(v:V),g•v=v→g=1)
    (K : PreAbstractSimplicialComplex V) (N : J→PreAbstractSimplicialComplex C)
    (hcommon : ∀s∈K,∃x,∀v∈s,x∈carrier v)
    (hnerve : ∀j (s:Finset C),s.Nonempty→∀x,
      (∀c∈s,x∈U j c)→s∈N j) :
    ∃a:J→V→C,
      (∀j v,coverVertexGood carrier U j v→carrier v⊆U j (a j v)) ∧
      (∀j (g:G) v,a j (g•v)=g•a j v) ∧
      ∀j s,s∈coverSubcomplex K carrier U j→s.image (a j)∈N j := by
  classical
  obtain ⟨a,ha,hequiv⟩ := exists_equivariant_cover_labels carrier U htransport hfree
  refine ⟨a,ha,hequiv,?_⟩
  intro j s hs
  obtain ⟨x,hx⟩ := hcommon s hs.1
  apply hnerve j (s.image (a j))
    (Finset.image_nonempty.mpr ((K.isRelLowerSet_faces hs.1).1)) x
  intro c hc
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
  exact ha j v (hs.2 v hv) (hx v hv)

end Action

/-- The selected chart may carry its own character action on target labels. -/
theorem exists_equivariant_chart_simplicial_maps
    {G J C V X : Type*} [Group G] [MulAction G V] [Nonempty C]
    [DecidableEq C] (actions : J→MulAction G C)
    (carrier : V→Set X) (U : J→C→Set X)
    (htransport : ∀(j:J)(g:G)(v:V)(c:C),carrier v⊆U j c →
      carrier (g•v)⊆U j ((actions j).smul g c))
    (hfree : ∀(g:G)(v:V),g•v=v→g=1)
    (K : PreAbstractSimplicialComplex V) (N : J→PreAbstractSimplicialComplex C)
    (hcommon : ∀s∈K,∃x,∀v∈s,x∈carrier v)
    (hnerve : ∀j (s:Finset C),s.Nonempty→∀x,
      (∀c∈s,x∈U j c)→s∈N j) :
    ∃a:J→V→C,
      (∀j v,coverVertexGood carrier U j v→carrier v⊆U j (a j v)) ∧
      (∀j (g:G) v,a j (g•v)=(actions j).smul g (a j v)) ∧
      ∀j s,s∈coverSubcomplex K carrier U j→s.image (a j)∈N j := by
  classical
  have hex (j:J) : ∃a:V→C,
      (∀v,coverVertexGood carrier U j v→carrier v⊆U j (a v)) ∧
      (∀(g:G) v,a (g•v)=(actions j).smul g (a v)) ∧
      ∀s,s∈coverSubcomplex K carrier U j→s.image a∈N j := by
    letI : MulAction G C := actions j
    obtain ⟨a,ha,hequiv,hsimp⟩ := exists_equivariant_cover_simplicial_maps
      carrier (fun (_:Unit)=>U j) (fun _ g v c hc=>htransport j g v c hc)
      hfree K (fun _=>N j) hcommon (fun _ s hs x hx=>hnerve j s hs x hx)
    exact ⟨a (),ha (),hequiv (),hsimp ()⟩
  choose a ha hequiv hsimp using hex
  exact ⟨a,ha,hequiv,hsimp⟩

theorem coverSubcomplex_stable_actions
    {G J C V X : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (actions : J→MulAction G C)
    (carrier : V→Set X) (U : J→C→Set X)
    (htransport : ∀(j:J)(g:G)(v:V)(c:C),carrier v⊆U j c →
      carrier (g•v)⊆U j ((actions j).smul g c))
    (K : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G)(s:Finset V),s∈K→s.image (g•·)∈K)
    (j : J) (g : G) (s : Finset V) (hs : s∈coverSubcomplex K carrier U j) :
    s.image (g•·)∈coverSubcomplex K carrier U j := by
  letI : MulAction G C := actions j
  exact coverSubcomplex_stable carrier (fun (_:Unit)=>U j)
    (fun _ g v c hc=>htransport j g v c hc) K hK () g s hs
end AsymptoticSierksma
