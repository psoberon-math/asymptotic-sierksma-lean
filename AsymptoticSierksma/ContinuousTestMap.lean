module
public import AsymptoticSierksma.GeometricTestMap

@[expose] public section
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section TestMap
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I]

/-- Adjoin the weight-detecting last coordinate to the geometric map. -/
def augmentedValue (f : RealSimplex I → D → ℝ) (x : RealSimplex I) : Option D → ℝ
  | none => 1
  | some j => f x j

/-- Weighted geometric values on the compact join parameter space. -/
def parameterTestValues (f : RealSimplex I → D → ℝ) (v : DeletedJoinParameters I C) :
    C → Option D → ℝ :=
  fun c j => v.val.1.val c * augmentedValue I D f (v.val.2 c) j

/-- Weighted values depend only on the actual deleted-join point, even at
zero-weight colors. -/
theorem parameterTestValues_eq_of_coordinates_eq (f : RealSimplex I → D → ℝ)
    (v w : DeletedJoinParameters I C)
    (h : parametersToDeletedJoin I C v = parametersToDeletedJoin I C w) :
    parameterTestValues I C D f v = parameterTestValues I C D f w := by
  have hw (c : C) : v.val.1.val c = w.val.1.val c := by
    have hh := congrArg (fun z => colorMass I C z c) h
    simpa only [colorMass_parameters] using hh
  funext c j
  by_cases hc : v.val.1.val c = 0
  · simp only [parameterTestValues, hc, ← hw c, zero_mul]
  · have hx : v.val.2 c = w.val.2 c := by
      apply Subtype.ext
      funext i
      apply mul_left_cancel₀ hc
      have hh := congrArg (fun z : DeletedJoin I C => z.val.val (i,c)) h
      simpa only [parametersToDeletedJoin, ← hw c] using hh
    simp only [parameterTestValues, hw c, hx]

/-- Weighted values on the actual barycentric deleted join. -/
def deletedJoinTestValues (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    C → Option D → ℝ :=
  parameterTestValues I C D f (deletedJoinToParameters I C z)

@[simp]
theorem deletedJoinTestValues_parameters (f : RealSimplex I → D → ℝ)
    (v : DeletedJoinParameters I C) :
    deletedJoinTestValues I C D f (parametersToDeletedJoin I C v) =
      parameterTestValues I C D f v :=
  parameterTestValues_eq_of_coordinates_eq I C D f _ _
    (parametersToDeletedJoin_rightInverse I C _)

theorem continuous_parameterTestValues (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (parameterTestValues I C D f) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro j
  cases j with
  | none =>
      change Continuous (fun v : DeletedJoinParameters I C => v.val.1.val c * 1)
      exact ((continuous_simplex_coordinate C c).comp
        (continuous_fst.comp continuous_subtype_val)).mul continuous_const
  | some j =>
      change Continuous (fun v : DeletedJoinParameters I C => v.val.1.val c * f (v.val.2 c) j)
      exact ((continuous_simplex_coordinate C c).comp
        (continuous_fst.comp continuous_subtype_val)).mul
        ((continuous_apply j).comp (hf.comp
          ((continuous_apply c).comp (continuous_snd.comp continuous_subtype_val))))

/-- Continuity includes vanishing color weights, by compact quotient descent. -/
theorem continuous_deletedJoinTestValues (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (deletedJoinTestValues I C D f) := by
  apply (quotientMap_parametersToDeletedJoin I C).continuous_iff.mpr
  have he : deletedJoinTestValues I C D f ∘ parametersToDeletedJoin I C =
      parameterTestValues I C D f := funext (deletedJoinTestValues_parameters I C D f)
  rw [he]
  exact continuous_parameterTestValues I C D f hf

/-- Projection onto the reduced coordinate representation, block by block. -/
def centerValues (g : C → D → ℝ) : C → D → ℝ :=
  fun c j => g c j - (∑ d : C, g d j) / (Fintype.card C : ℝ)

variable [Nonempty C]

theorem centerValues_eq_zero_iff (g : C → D → ℝ) :
    centerValues C D g = 0 ↔ ∀ c d, g c = g d := by
  constructor
  · intro h c d
    funext j
    have hc := congrFun (congrFun h c) j
    have hd := congrFun (congrFun h d) j
    change g c j - (∑ d : C, g d j) / (Fintype.card C : ℝ) = 0 at hc
    change g d j - (∑ d : C, g d j) / (Fintype.card C : ℝ) = 0 at hd
    linarith
  · intro h
    funext c j
    have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [centerValues, fun d => congrFun (h d c) j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn, Pi.zero_apply, sub_self]

/-- The actual continuous test map into the reduced regular representation
repeated once for each geometric coordinate and once for the weights. -/
def geometricTestMap (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    C → Option D → ℝ :=
  centerValues C (Option D) (deletedJoinTestValues I C D f z)

theorem continuous_geometricTestMap (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (geometricTestMap I C D f) := by
  have hv := continuous_deletedJoinTestValues I C D f hf
  unfold geometricTestMap centerValues
  fun_prop

end TestMap
end AsymptoticSierksma
