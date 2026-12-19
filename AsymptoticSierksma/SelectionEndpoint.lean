module
public import AsymptoticSierksma.SelectionIidFinal
public import AsymptoticSierksma.SelectionCouplingSubsets
@[expose] public section
noncomputable section
namespace AsymptoticSierksma

/-- Actual subsets of the original labels whose image hull contains the point.
Repeated point images remain distinct indexed vertices. -/
def selectionContainingSubsets (d N : ℕ) (x : Fin N → Fin d → ℝ) (z : Fin d → ℝ) :
    Finset (Finset (Fin N)) := by
  classical
  exact (Finset.univ.powersetCard (d+1)).filter
    (fun s => z ∈ convexHull ℝ (x '' (s : Set (Fin N))))

/-- The exact finite first-distinct coupling on the original subset statistic. -/
theorem selection_iid_depth_le_subset_depth (d N : ℕ) (hN : d+1≤N)
    (x : Fin N→Fin d→ℝ) (z : Fin d→ℝ) :
    uniformCountingProbability (fun b:Fin (d+1)→Fin N=>z∈iidBlockHull (d+1) x b) ≤
      ((selectionContainingSubsets d N x z).card:ℚ)/(N.choose (d+1):ℚ) := by
  classical
  have h := iid_hull_fraction_le_powersetCard (α:=Fin N) (k:=d+1) (by simpa only [Fintype.card_fin] using hN) x z
  simp only [Fintype.card_fin] at h
  unfold uniformCountingProbability selectionContainingSubsets
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  convert h using 1
  congr 2

/-- Conditional assembly isolates the finite prime count input. The same iid
maximizing point is used for every prime, then the finite first-distinct
coupling converts its depth into the ordinary subset count. -/
theorem first_selection_of_finite_probability (d N : ℕ) (hN : d+1≤N)
    (x : Fin N→Fin d→ℝ)
    (hfinite : ∀p:ℕ,p.Prime→d<p→∃L:ℕ,
      p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*L ∧
      (L:ℚ)*((p.factorial:ℚ)*((d+1).factorial:ℚ)^p)/((p*(d+1)).factorial:ℚ)≤
        uniformCountingProbability (fun w:Fin p→Fin (d+1)→Fin N=>
          (⋂i,iidBlockHull (d+1) x (w i)).Nonempty)) :
    ∃z,Nat.factorial (d+1)*N.choose (d+1)≤
      (4*(d+1))^(d+1)*(selectionContainingSubsets d N x z).card := by
  have hNpos : 0<N := by omega
  letI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  obtain ⟨z,hz⟩ := selection_iid_depth_lower_of_finite_probability d x hfinite
  have hdepth := selection_iid_depth_le_subset_depth d N hN x z
  have hdepthR := (Rat.cast_le (K:=ℝ)).mpr hdepth
  simp only [Rat.cast_div,Rat.cast_natCast] at hdepthR
  have hbound := hz.trans (mul_le_mul_of_nonneg_left hdepthR
    (by positivity : (0:ℝ)≤(4*((d+1:ℕ):ℝ))^(d+1)))
  rw [←mul_div_assoc] at hbound
  have hchoose : (0:ℝ)<N.choose (d+1) := by exact_mod_cast Nat.choose_pos hN
  have h := (le_div_iff₀ hchoose).mp hbound
  refine ⟨z,?_⟩
  exact_mod_cast h

end AsymptoticSierksma
