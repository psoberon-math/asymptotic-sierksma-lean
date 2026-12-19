module
public import AsymptoticSierksma.SignTupleCochains
public import AsymptoticSierksma.ListCarryGlobal
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The literal sign cup power, extended by zero to lists of other lengths. -/
def listSignCochain {V : Type*} (n : ℕ) (a : V→ZMod 2) : List V→ZMod 2 :=
  tupleListCochain (n+1) (fun w=>signCupCoefficient n (fun i=>a (w i)))

/-- The explicit degree-n correction between (n+1)-fold sign powers. -/
def listSignPrimitive {V : Type*} (n : ℕ) (a b : V→ZMod 2) : List V→ZMod 2 :=
  tupleListCochain (n+1) (signTuplePrimitive n a b)

theorem listSignCochain_cocycle_ofFn {V : Type*} (n : ℕ) (a : V→ZMod 2)
    (w : Fin (n+2)→V) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord (List.ofFn w))=0 := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listSignCochain,tupleListCochain_ofFn]
  exact signCupCoefficient_cocycle n a w

theorem listSignPrimitive_coboundary_ofFn {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (w : Fin (n+2)→V) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord (List.ofFn w))=
      listSignCochain (n+1) b (List.ofFn w)-listSignCochain (n+1) a (List.ofFn w) := by
  rw [evalListCochain,eval_orderedListBoundaryWord_ofFn]
  simp only [listSignPrimitive,tupleListCochain_ofFn,listSignCochain]
  exact signTuplePrimitive_coboundary n a b w

theorem listSignCochain_cocycle {V : Type*} (n : ℕ) (a : V→ZMod 2)
    (l : List V) (hl : l.length=n+2) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord l)=0 := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listSignCochain_cocycle_ofFn n a w

theorem listSignPrimitive_coboundary {V : Type*} (n : ℕ) (a b : V→ZMod 2)
    (l : List V) (hl : l.length=n+2) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=
      listSignCochain (n+1) b l-listSignCochain (n+1) a l := by
  obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
  exact listSignPrimitive_coboundary_ofFn n a b w

/-- Closure holds on every integral list chain, including repeated vertices. -/
theorem listSignCochain_cocycle_all {V : Type*} (n : ℕ) (a : V→ZMod 2) (l : List V) :
    evalListCochain (listSignCochain n a) (orderedListBoundaryWord l)=0 := by
  by_cases hl : l.length=n+2
  · exact listSignCochain_cocycle n a l hl
  · apply listChainMap_zero_of_supported _
      {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
    intro m hm
    have hn : m.length≠n+1 := by have := hm.1; omega
    simp [listSignCochain,tupleListCochain,hn]

/-- Naturality is a genuine coboundary identity on every integral list chain. -/
theorem listSignPrimitive_coboundary_all {V : Type*} (n : ℕ) (a b : V→ZMod 2) (l : List V) :
    evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=
      listSignCochain (n+1) b l-listSignCochain (n+1) a l := by
  by_cases hl : l.length=n+2
  · exact listSignPrimitive_coboundary n a b l hl
  · have hz : evalListCochain (listSignPrimitive n a b) (orderedListBoundaryWord l)=0 := by
      apply listChainMap_zero_of_supported _
        {m | m.length+1=l.length ∧ m.Sublist l} _ (orderedListBoundaryWord_sublist l)
      intro m hm
      have hn : m.length≠n+1 := by have := hm.1; omega
      simp [listSignPrimitive,tupleListCochain,hn]
    simpa [listSignCochain,tupleListCochain,hl] using hz

theorem listSignCochain_comp_boundary {V : Type*} (n : ℕ) (a : V→ZMod 2) :
    (evalListCochain (listSignCochain n a)).comp (orderedListBoundary V)=0 := by
  ext l
  simp [Finsupp.lsingle_apply,listSignCochain_cocycle_all]

theorem listSignPrimitive_comp_boundary {V : Type*} (n : ℕ) (a b : V→ZMod 2) :
    (evalListCochain (listSignPrimitive n a b)).comp (orderedListBoundary V)=
      evalListCochain (listSignCochain (n+1) b)-evalListCochain (listSignCochain (n+1) a) := by
  ext l
  simp [Finsupp.lsingle_apply,listSignPrimitive_coboundary_all]

theorem signCupCoefficient_translate (n : ℕ) (c : Fin (n+1)→ZMod 2) (t : ZMod 2) :
    signCupCoefficient n (fun i=>c i+t)=signCupCoefficient n c := by
  simp only [signCupCoefficient,signEdge_translate]

theorem listSignCochain_map {V W : Type*} (n : ℕ) (a : V→ZMod 2) (b : W→ZMod 2)
    (f : V→W) (t : ZMod 2) (h : ∀v,b (f v)=a v+t) (l : List V) :
    listSignCochain n b (l.map f)=listSignCochain n a l := by
  by_cases hl : l.length=n+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listSignCochain,tupleListCochain_ofFn,Function.comp_apply,h]
    exact signCupCoefficient_translate n _ t
  · simp [listSignCochain,tupleListCochain,hl]

/-- The explicit correction is invariant under simultaneous equivariant
changes of both label functions, hence descends to genuine orbit cochains. -/
theorem listSignPrimitive_map {V W : Type*} (n : ℕ)
    (a a' : V→ZMod 2) (b b' : W→ZMod 2) (f : V→W) (t : ZMod 2)
    (ha : ∀v,b (f v)=a v+t) (hb : ∀v,b' (f v)=a' v+t) (l : List V) :
    listSignPrimitive n b b' (l.map f)=listSignPrimitive n a a' l := by
  by_cases hl : l.length=n+1
  · obtain ⟨w,rfl⟩ := exists_ofFn_of_length l hl
    simp only [List.map_ofFn,listSignPrimitive,tupleListCochain_ofFn,Function.comp_apply]
    simp only [Function.comp_def]
    rw [signTuplePrimitive_comp n b b' f w]
    have ha' : (fun v=>b (f v))=fun v=>a v+t := funext ha
    have hb' : (fun v=>b' (f v))=fun v=>a' v+t := funext hb
    rw [ha',hb',signTuplePrimitive_translate]
  · simp [listSignPrimitive,tupleListCochain,hl]

end AsymptoticSierksma
