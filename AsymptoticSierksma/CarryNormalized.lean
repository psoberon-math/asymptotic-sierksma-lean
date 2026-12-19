module
public import AsymptoticSierksma.CarryCup
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- The ordered carry cup cochain is normalized: repeating either endpoint
of an adjacent edge makes the corresponding carry factor vanish. -/
theorem carryCupCoefficient_eq_zero_of_adjacent_eq (p k : ℕ)
    (c : Fin (2*k+1) → ZMod p) (j : Fin (2*k))
    (h : c j.castSucc=c j.succ) : carryCupCoefficient p k c=0 := by
  unfold carryCupCoefficient
  let i : Fin k := ⟨j.val/2,by omega⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  dsimp [i]
  rcases Nat.mod_two_eq_zero_or_one j.val with heven | hodd
  · have e0 : (⟨2*(j.val/2),by omega⟩ : Fin (2*k+1))=j.castSucc := by
      apply Fin.ext
      simp only [Fin.val_castSucc]
      omega
    have e1 : (⟨2*(j.val/2)+1,by omega⟩ : Fin (2*k+1))=j.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [e0,e1,h]
    exact carry_repeat_left p _ _
  · have e1 : (⟨2*(j.val/2)+1,by omega⟩ : Fin (2*k+1))=j.castSucc := by
      apply Fin.ext
      simp only [Fin.val_castSucc]
      omega
    have e2 : (⟨2*(j.val/2)+2,by omega⟩ : Fin (2*k+1))=j.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [e1,e2,h]
    exact carry_repeat_right p _ _

end AsymptoticSierksma
