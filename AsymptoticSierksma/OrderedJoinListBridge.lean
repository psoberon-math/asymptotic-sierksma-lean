module
public import AsymptoticSierksma.OrderedJoin
public import AsymptoticSierksma.ListCarryCochains
public import AsymptoticSierksma.ZeroFreeComplex

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual ordered list of original position/color vertices of a face. -/
def OrderedJoinFace.vertexWord {N q : ℕ} {H : Type*} (σ : OrderedJoinFace N q H) :
    List (Fin (N+1) × H) := List.ofFn (fun i => (σ.positions i,σ.colors i))

@[simp] theorem OrderedJoinFace.vertexWord_length {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) : σ.vertexWord.length=q+1 := by
  simp [vertexWord]

theorem OrderedJoinFace.vertexWord_nodup {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N q H) : σ.vertexWord.Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  exact σ.positions.injective (congrArg Prod.fst hij)

def OrderedJoinFace.vertexSet {N q : ℕ} {H : Type*} (σ : OrderedJoinFace N q H) :
    Finset (Fin (N+1) × H) := by
  classical
  exact σ.vertexWord.toFinset

theorem OrderedJoinFace.vertexSet_isFace {N q : ℕ} {H : Type*} [Fintype H]
    (σ : OrderedJoinFace N q H) : IsDeletedJoinFace (Fin (N+1)) H σ.vertexSet := by
  classical
  refine ⟨?_,?_⟩
  · exact ⟨(σ.positions 0,σ.colors 0), by simp [vertexSet,vertexWord]⟩
  · intro i c d hc hd
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hc)
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hd)
    have he : j=k := σ.positions.injective ((congrArg Prod.fst hj).trans (congrArg Prod.fst hk).symm)
    subst k
    exact (congrArg Prod.snd hj).symm.trans (congrArg Prod.snd hk)

theorem OrderedJoinFace.vertexWord_delete {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) :
    (σ.delete i).vertexWord =
      List.ofFn (fun j : Fin (q+1) => (σ.positions (i.succAbove j),σ.colors (i.succAbove j))) := rfl

theorem OrderedJoinFace.vertexWord_translate {N q : ℕ} {H : Type*} [AddCommGroup H]
    (σ : OrderedJoinFace N q H) (t : H) :
    (σ.translate t).vertexWord = σ.vertexWord.map (fun v => (v.1,v.2+t)) := by
  simp only [vertexWord,translate,List.map_ofFn]
  rfl

/-- The true face differential is exactly evaluation on the integral list boundary. -/
theorem joinCoboundaryRaw_eq_listBoundary {F H : Type*} [Field F] [AddCommGroup H]
    {N q : ℕ} (φ : List (Fin (N+1) × H) → F) (σ : OrderedJoinFace N (q+1) H) :
    joinCoboundaryRaw F H (fun τ => φ τ.vertexWord) σ =
      evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  rw [evalListCochain,OrderedJoinFace.vertexWord,eval_orderedListBoundaryWord_ofFn]
  rfl

/-- Invariant list cochains restrict to genuine ordered quotient cochains. -/
def orderedJoinCochainOfList {F H : Type*} [Field F] [AddCommGroup H]
    (N q : ℕ) (φ : List (Fin (N+1) × H) → F)
    (hinv : ∀ l t, φ (l.map (fun v => (v.1,v.2+t)))=φ l) : OrderedJoinCochain F H N q :=
  ⟨fun σ => φ σ.vertexWord, by
    intro σ t
    change φ (σ.translate t).vertexWord = φ σ.vertexWord
    rw [OrderedJoinFace.vertexWord_translate]
    exact hinv _ _⟩

/-- The list carry really restricts to the exact reference already evaluated. -/
theorem listCarryCochain_vertexWord (p k : ℕ) [Fact p.Prime]
    (σ : OrderedJoinFace (2*k) (2*k) (ZMod p)) :
    listCarryCochain p k (Prod.snd : Fin (2*k+1) × ZMod p → ZMod p) σ.vertexWord =
      carryCupCoefficient p k σ.colors := by
  simp only [listCarryCochain,OrderedJoinFace.vertexWord,tupleListCochain_ofFn]

end AsymptoticSierksma
