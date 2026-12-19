module
public import AsymptoticSierksma.AffineDiskPath

/-! Recognition of actual unit-step base paths as the precise finite
staircase orders used by the disk-independent counting theorem. -/

@[expose] public section
noncomputable section
namespace AsymptoticSierksma

theorem finset_prefixCard_succ {n:ℕ} (s:Finset (Fin n)) (j:Fin n) :
    (s.filter (fun i=>i.val<j.val+1)).card=
      (s.filter (fun i=>i.val<j.val)).card+if j∈s then 1 else 0 := by
  classical
  by_cases hj:j∈s
  · have he : s.filter (fun i=>i.val<j.val+1)=insert j (s.filter (fun i=>i.val<j.val)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · intro hi
        by_cases h:i=j
        · exact Or.inl h
        · exact Or.inr ⟨hi.1,by have hn:i.val≠j.val := fun hn=>h (Fin.ext hn);omega⟩
      · rintro (rfl|hi)
        · exact ⟨hj,by omega⟩
        · exact ⟨hi.1,by omega⟩
    rw [he,Finset.card_insert_of_notMem (by simp),ite_eq_left hj]
  · have he : s.filter (fun i=>i.val<j.val+1)=s.filter (fun i=>i.val<j.val) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hi
        refine ⟨hi.1,?_⟩
        have hn:i.val≠j.val := by intro hn;exact hj ((Fin.ext hn) ▸ hi.1)
        omega
      · intro hi
        exact ⟨hi.1,by omega⟩
    rw [he,ite_eq_right hj,add_zero]

/-- A base coordinate with unit or stationary steps is exactly the prefix
count of its increasing-step set. In particular, it determines an actual
staircase order with the prescribed number of input steps. -/
theorem exists_affineDiskStepOrder_of_unit_path {n m:ℕ}
    (ρ:Fin (n+1)→Fin (m+1)) (hzero:ρ 0=0) (hlast:ρ (Fin.last n)=Fin.last m)
    (hstep:∀i:Fin n,(ρ i.succ).val=(ρ i.castSucc).val ∨
      (ρ i.succ).val=(ρ i.castSucc).val+1) :
    ∃o:AffineDiskStepOrder n m,∀j,affineDiskInputPosition o j=ρ j := by
  classical
  let s:Finset (Fin n) := Finset.univ.filter (fun i=>(ρ i.succ).val=(ρ i.castSucc).val+1)
  have hpref (j:ℕ) (hj:j≤n) :
      (s.filter (fun i=>i.val<j)).card=(ρ ⟨j,by omega⟩).val := by
    induction j with
    | zero => simpa [hzero]
    | succ j ih =>
      let i:Fin n := ⟨j,by omega⟩
      have hi := ih (by omega)
      have hi' : (s.filter (fun a=>a.val<j)).card=(ρ i.castSucc).val := hi
      have hcard := finset_prefixCard_succ s i
      change (s.filter (fun a=>a.val<j+1)).card=_ at hcard
      rw [hcard,hi']
      change (ρ i.castSucc).val+(if i∈s then 1 else 0)=(ρ i.succ).val
      rcases hstep i with he|he
      · have hn:i∉s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];omega
        rw [ite_eq_right hn,add_zero,he]
      · have hm:i∈s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];exact he
        rw [ite_eq_left hm,he]
  have hs:s.card=m := by
    have h := hpref n (le_refl n)
    have he:s.filter (fun i:Fin n=>i.val<n)=s := by ext i;simp
    rw [he] at h
    change s.card=(ρ (Fin.last n)).val at h
    simpa only [hlast,Fin.val_last] using h
  refine ⟨⟨s,hs⟩,?_⟩
  intro j
  apply Fin.ext
  exact hpref j.val (Nat.le_of_lt_succ j.isLt)

/-- The same recognition interface with adjacent monotonicity and a unit
upper bound, convenient for geometric prism-support induction. -/
theorem exists_affineDiskStepOrder_of_adjacent_bounds {n m:ℕ}
    (ρ:Fin (n+1)→Fin (m+1)) (hzero:ρ 0=0) (hlast:ρ (Fin.last n)=Fin.last m)
    (hstep:∀i:Fin n,(ρ i.castSucc).val≤(ρ i.succ).val ∧
      (ρ i.succ).val≤(ρ i.castSucc).val+1) :
    ∃o:AffineDiskStepOrder n m,∀j,affineDiskInputPosition o j=ρ j := by
  apply exists_affineDiskStepOrder_of_unit_path ρ hzero hlast
  intro i
  have h := hstep i
  omega

end AsymptoticSierksma
