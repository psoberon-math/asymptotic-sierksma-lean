module
public import AsymptoticSierksma.AffineDiskGridSupport
public import AsymptoticSierksma.PrimeSourceAction

/-! The concrete cyclic action on every fine-grid slot, and freeness of
faces whose projected base labels lie in one genuine deleted-join face. -/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

@[simp] theorem affineGridCubeMap_id {V:Type*} (L q:ℕ) :
    affineGridCubeMap L (id:V→V) q=id := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext v
    rcases v with ⟨v,i⟩
    simp only [affineGridCubeMap,Prod.map_apply,ih,id_eq]

theorem affineGridCubeMap_comp {U V W:Type*} (L q:ℕ) (f:V→W) (g:U→V) :
    affineGridCubeMap L (f∘g) q=affineGridCubeMap L f q∘affineGridCubeMap L g q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext v
    rcases v with ⟨v,i⟩
    simp only [affineGridCubeMap,Prod.map_apply,ih,Function.comp_apply,id_eq]

/-- Translation acts on the original color and leaves every disk coordinate fixed. -/
instance affineGridCubeColorAction (L q:ℕ) (I H:Type*) [AddCommGroup H] :
    MulAction (Multiplicative H) (affineGridCubeSlots L (I×H) q) where
  smul g v := affineGridCubeMap L (fun x:I×H=>(x.1,g.toAdd+x.2)) q v
  one_smul v := by
    have he:(fun x:I×H=>(x.1,(1:Multiplicative H).toAdd+x.2))=id := by
      funext x
      simp
    change affineGridCubeMap L _ q v=v
    rw [he,affineGridCubeMap_id]
    rfl
  mul_smul g h v := by
    have he:(fun x:I×H=>(x.1,(g*h).toAdd+x.2))=
        (fun x:I×H=>(x.1,g.toAdd+x.2))∘(fun x:I×H=>(x.1,h.toAdd+x.2)) := by
      funext x
      change (x.1,(g.toAdd+h.toAdd)+x.2)=(x.1,g.toAdd+(h.toAdd+x.2))
      congr 1
      exact add_assoc _ _ _
    change affineGridCubeMap L _ q v=affineGridCubeMap L _ q (affineGridCubeMap L _ q v)
    rw [he,affineGridCubeMap_comp]
    rfl

theorem affineGridCube_smul_eq_map {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    g • v=affineGridCubeMap L (fun x:I×H=>(x.1,x.2+g.toAdd)) q v := by
  change affineGridCubeMap L _ q v=_
  congr 2
  funext x
  rw [add_comm g.toAdd]

@[simp] theorem gridCubeBase_map {V W:Type*} (L q:ℕ) (f:V→W)
    (v:affineGridCubeSlots L V q) :
    gridCubeBase L q (affineGridCubeMap L f q v)=f (gridCubeBase L q v) := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih v.1

@[simp] theorem gridCubeBase_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    gridCubeBase L q (g • v)=((gridCubeBase L q v).1,g.toAdd+(gridCubeBase L q v).2) := by
  change gridCubeBase L q (affineGridCubeMap L _ q v)=_
  exact gridCubeBase_map L q _ v

@[simp] theorem gridCubeCoordinates_map {V W:Type*} (L q:ℕ) (f:V→W)
    (v:affineGridCubeSlots L V q) :
    gridCubeCoordinates L q (affineGridCubeMap L f q v)=gridCubeCoordinates L q v := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Fin.snoc (α:=fun _=>Fin (L+1)) (gridCubeCoordinates L q (affineGridCubeMap L f q v.1)) v.2=_
    rw [ih]
    rfl

@[simp] theorem gridCubeCoordinates_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (v:affineGridCubeSlots L (I×H) q) :
    gridCubeCoordinates L q (g • v)=gridCubeCoordinates L q v := by
  change gridCubeCoordinates L q (affineGridCubeMap L _ q v)=_
  exact gridCubeCoordinates_map L q _ v

/-- Finite grid faces have trivial stabilizer whenever each horizontal
position carries at most one color. Repeated base vertices are allowed. -/
theorem affineGridCube_face_free_of_base_unique {I H:Type*} [AddCommGroup H]
    (L q:ℕ) [DecidableEq (affineGridCubeSlots L (I×H) q)]
    (s:Finset (affineGridCubeSlots L (I×H) q)) (hs:s.Nonempty)
    (hunique:∀v∈s,∀w∈s,(gridCubeBase L q v).1=(gridCubeBase L q w).1→
      (gridCubeBase L q v).2=(gridCubeBase L q w).2)
    (g:Multiplicative H) (hfix:g • s=s) : g=1 := by
  classical
  obtain ⟨v,hv⟩ := hs
  have hgv:g • v∈s := by
    rw [←hfix]
    exact Finset.smul_mem_smul_finset hv
  have he := hunique (g • v) hgv v hv (by simp)
  simp only [gridCubeBase_smul] at he
  change g.toAdd=0
  exact add_right_cancel (he.trans (zero_add _).symm)

/-- Containment of the projected base in one actual horizontal join face
is sufficient for freeness of every nonempty grid face. -/
theorem affineGridCube_face_free_of_base_face {I H:Type*} [Fintype I] [Fintype H]
    [AddCommGroup H] (L q:ℕ) [DecidableEq (affineGridCubeSlots L (I×H) q)]
    (s:Finset (affineGridCubeSlots L (I×H) q)) (hs:s.Nonempty)
    (B:Finset (I×H)) (hB:IsDeletedJoinFace I H B)
    (hbase:∀v∈s,gridCubeBase L q v∈B)
    (g:Multiplicative H) (hfix:g • s=s) : g=1 := by
  apply affineGridCube_face_free_of_base_unique L q s hs _ g hfix
  intro v hv w hw he
  exact hB.2 _ _ _ (hbase v hv) (by simpa only [he,Prod.mk.eta] using hbase w hw)

/-- Naturality for the actual group action on base and grid vertices. -/
theorem affineGridCubePrism_smul {I H:Type*} [AddCommGroup H] (L q:ℕ)
    (g:Multiplicative H) (c:OrderedListChain (I×H)) :
    orderedListChainMap (fun v:affineGridCubeSlots L (I×H) q=>g • v)
      (affineGridCubePrism L q c)=
      affineGridCubePrism L q (orderedListChainMap (fun v:I×H=>g • v) c) := by
  exact affineGridCubePrism_natural L q (fun v:I×H=>g • v) c

/-- Every actual prism vertex projects to one of the original base vertices. -/
theorem GridPrismTuple_base_mem {V:Type*} {L m q:ℕ} {x:Fin (m+1)→V}
    {w:Fin (m+q+1)→affineGridCubeSlots L V q} (hw:GridPrismTuple L x q w) :
    ∀j,∃i,gridCubeBase L q (w j)=x i := by
  induction q with
  | zero =>
    subst w
    intro j
    exact ⟨j,rfl⟩
  | succ q ih =>
    obtain ⟨u,hu,a,j,rfl⟩ := hw
    intro t
    by_cases ht:t.val≤j.val
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_left ht,
        Prod.map_apply,id_eq,gridCubeBase]
      exact ih hu ⟨t.val,by omega⟩
    · simp only [Function.comp_apply,affineIntervalPrismVertex,dite_eq_right ht,
        Prod.map_apply,id_eq,gridCubeBase]
      exact ih hu ⟨t.val-1,by omega⟩

/-- Projection of the support of the actual signed prism stays in its actual
horizontal base face, even when base vertices repeat across disk coordinates. -/
theorem affineGridCubePrism_support_base_mem {V:Type*} {m:ℕ} (L q:ℕ)
    (x:Fin (m+1)→V) (l:List (affineGridCubeSlots L V q))
    (hl:l∈(affineGridCubePrism L q (Finsupp.single (List.ofFn x) 1)).support)
    (v:affineGridCubeSlots L V q) (hv:v∈l) : gridCubeBase L q v∈List.ofFn x := by
  obtain ⟨w,hw,rfl⟩ := affineGridCubePrism_support_word L q x l hl
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨i,hi⟩ := GridPrismTuple_base_mem hw j
  exact List.mem_ofFn.mpr ⟨i,hi.symm⟩

end AsymptoticSierksma
