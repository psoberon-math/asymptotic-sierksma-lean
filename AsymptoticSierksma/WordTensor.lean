module
public import AsymptoticSierksma.WordQuotient
public import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
open scoped BigOperators TensorProduct
set_option maxHeartbeats 800000
namespace AsymptoticSierksma

section MultilinearDescent
variable {F I M N : Type*} [Field F] [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Multilinear maps which kill a submodule in every coordinate depend only
on the coordinate classes. -/
theorem multilinear_eq_of_sub_mem (U : Submodule F M)
    (f : MultilinearMap F (fun _ : I => M) N)
    (hkill : ∀ v i x, x ∈ U → f (Function.update v i x) = 0)
    (v w : I → M) (h : ∀ i, v i - w i ∈ U) : f v = f w := by
  classical
  have hfin : ∀ s : Finset I, f (s.piecewise v w) = f w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.piecewise_insert, f.map_update]
        have hm : s.piecewise v w i - v i ∈ U := by
          rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
          simpa only [neg_sub] using U.neg_mem (h i)
        rw [hkill _ i _ hm, sub_zero, ih]
  simpa using hfin Finset.univ

/-- A linear section of a vector-space quotient. -/
def quotientLinearSection (U : Submodule F M) : (M ⧸ U) →ₗ[F] M :=
  Classical.choose (U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective))

@[simp]
theorem quotientLinearSection_mkQ (U : Submodule F M) (z : M ⧸ U) :
    U.mkQ (quotientLinearSection U z) = z :=
  LinearMap.congr_fun (Classical.choose_spec (U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective))) z

/-- A multilinear map on a quotient, constructed with a linear section;
the following theorem proves that it has the required quotient values. -/
def multilinearQuotientLift (U : Submodule F M)
    (f : MultilinearMap F (fun _ : I => M) N) :
    MultilinearMap F (fun _ : I => M ⧸ U) N :=
  f.compLinearMap (fun _ => quotientLinearSection U)

theorem multilinearQuotientLift_mkQ (U : Submodule F M)
    (f : MultilinearMap F (fun _ : I => M) N)
    (hkill : ∀ v i x, x ∈ U → f (Function.update v i x) = 0) (v : I → M) :
    multilinearQuotientLift U f (fun i => U.mkQ (v i)) = f v := by
  apply multilinear_eq_of_sub_mem U f hkill
  intro i
  apply (Submodule.Quotient.eq U).mp
  exact quotientLinearSection_mkQ U (U.mkQ (v i))

end MultilinearDescent

section TensorPresentation
variable (F I J : Type*) [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

/-- The all-colors vector in the one-factor free module. -/
def allColors : J →₀ F := ∑ j : J, Finsupp.single j 1

/-- The one-factor color space from the manuscript. -/
abbrev ColorQuotient := (J →₀ F) ⧸ Submodule.span F {allColors F J}

/-- The image of a color in the one-factor quotient. -/
def colorClass (j : J) : ColorQuotient F J :=
  (Submodule.span F {allColors F J}).mkQ (Finsupp.single j 1)

/-- The literal tensor product of the manuscript's one-factor spaces. -/
abbrev ColorTensor := ⨂[F] (_ : I), ColorQuotient F J

/-- The elementary tensor corresponding to a word. -/
def wordTensor (w : I → J) : ColorTensor F I J :=
  PiTensorProduct.tprod F (fun i => colorClass F J (w i))

/-- The multilinear word expansion, already reduced modulo color relations. -/
def freeWordMultilinear : MultilinearMap F (fun _ : I => J →₀ F) (WordQuotient F I J) := by
  classical
  exact ((wordColorRelations F I J).mkQ.comp
    (PiTensorProduct.ofFinsuppEquiv' (R := F) (κ := fun _ : I => J)).toLinearMap).compMultilinearMap
      (PiTensorProduct.tprod F)

@[simp]
theorem freeWordMultilinear_single (w : I → J) :
    freeWordMultilinear F I J (fun i => Finsupp.single (w i) 1) = wordClass F I J w := by
  classical
  simp [freeWordMultilinear, wordClass]

/-- The expanded word map kills the all-colors vector even with arbitrary
vectors in all the other tensor factors. -/
theorem freeWordMultilinear_allColors (v : I → J →₀ F) (i : I) :
    freeWordMultilinear F I J (Function.update v i (allColors F J)) = 0 := by
  classical
  let f := freeWordMultilinear F I J
  let g := f.domDomRestrict (fun j => j ≠ i) (fun _ => allColors F J)
  have hg : g = 0 := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun (_ : {j : I // j ≠ i}) (x : J) => Finsupp.single x (1 : F))
      (fun _ => (Finsupp.basisSingleOne : Module.Basis J F (J →₀ F)).span_eq)
    intro w
    let w' : I → J := fun j => if h : j = i then Classical.choice ‹Nonempty J› else w ⟨j,h⟩
    have he : g (fun j => Finsupp.single (w j) 1) =
        f (Function.update (fun j => Finsupp.single (w' j) 1) i (allColors F J)) := by
      change f (fun j => if h : j ≠ i then Finsupp.single (w ⟨j,h⟩) 1
        else allColors F J) = _
      apply congrArg f
      funext j
      by_cases hj : j = i
      · subst j; simp [g, MultilinearMap.domDomRestrict_apply]
      · simp [g, MultilinearMap.domDomRestrict_apply, Function.update_of_ne hj, w', hj]
    rw [he]
    change f (Function.update (fun j => Finsupp.single (w' j) 1) i
      (∑ x : J, Finsupp.single x 1)) = 0
    rw [f.map_update_sum]
    have hu (x : J) : Function.update (fun j => Finsupp.single (w' j) (1 : F)) i
        (Finsupp.single x 1) = fun j => Finsupp.single (Function.update w' i x j) 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    calc
      _ = ∑ x : J, wordClass F I J (Function.update w' i x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hu x]
        exact freeWordMultilinear_single F I J _
      _ = 0 := wordClass_sum_update w' i
  have he : g (fun j => v j) = f (Function.update v i (allColors F J)) := by
    change f (fun j => if h : j ≠ i then v j else allColors F J) = _
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [g, MultilinearMap.domDomRestrict_apply]
    · simp [g, MultilinearMap.domDomRestrict_apply, Function.update_of_ne hj, hj]
  rw [← he, hg]
  rfl

/-- The entire one-factor relation span lies in the kernel in every coordinate. -/
theorem freeWordMultilinear_kills_span (v : I → J →₀ F) (i : I) (x : J →₀ F)
    (hx : x ∈ Submodule.span F {allColors F J}) :
    freeWordMultilinear F I J (Function.update v i x) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [MultilinearMap.map_update_smul, freeWordMultilinear_allColors, smul_zero]

/-- The literal tensor space maps to the presentation by multilinear quotient descent. -/
def colorTensorToWordQuotient : ColorTensor F I J →ₗ[F] WordQuotient F I J :=
  PiTensorProduct.lift (multilinearQuotientLift (Submodule.span F {allColors F J})
    (freeWordMultilinear F I J))

@[simp]
theorem colorTensorToWordQuotient_wordTensor (w : I → J) :
    colorTensorToWordQuotient F I J (wordTensor F I J w) = wordClass F I J w := by
  rw [colorTensorToWordQuotient, wordTensor, PiTensorProduct.lift.tprod]
  exact (multilinearQuotientLift_mkQ _ _ (freeWordMultilinear_kills_span F I J)
    (fun i => Finsupp.single (w i) 1)).trans (freeWordMultilinear_single F I J w)

local instance : AddCommGroup (ColorTensor F I J) := Module.addCommMonoidToAddCommGroup F

theorem colorClass_sum : (∑ j : J, colorClass F J j) = 0 := by
  classical
  rw [show (∑ j : J, colorClass F J j) =
      (Submodule.span F {allColors F J}).mkQ (allColors F J) by
        exact (map_sum (Submodule.span F {allColors F J}).mkQ (fun j => Finsupp.single j (1 : F)) Finset.univ).symm]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem wordTensor_sum_update (w : I → J) (i : I) :
    (∑ x : J, wordTensor F I J (Function.update w i x)) = 0 := by
  classical
  have hu (x : J) : (fun j => colorClass F J (Function.update w i x j)) =
      Function.update (fun j => colorClass F J (w j)) i (colorClass F J x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  simp_rw [wordTensor, hu]
  rw [← MultilinearMap.map_update_sum, colorClass_sum, MultilinearMap.map_update_zero]

def wordQuotientToColorTensor : WordQuotient F I J →ₗ[F] ColorTensor F I J :=
  wordQuotientLift (wordTensor F I J) (wordTensor_sum_update F I J)

@[simp]
theorem wordQuotientToColorTensor_wordClass (w : I → J) :
    wordQuotientToColorTensor F I J (wordClass F I J w) = wordTensor F I J w :=
  wordQuotientLift_wordClass _ _ _

theorem colorClass_span_eq_top : Submodule.span F (Set.range (colorClass F J)) = ⊤ := by
  classical
  have hbase : Submodule.span F (Set.range (fun j : J => Finsupp.single j (1 : F))) = ⊤ :=
    (Finsupp.basisSingleOne : Module.Basis J F (J →₀ F)).span_eq
  have h := congrArg (Submodule.map (Submodule.span F {allColors F J}).mkQ) hbase
  rw [Submodule.map_span, ← Set.range_comp] at h
  have hr : LinearMap.range (Submodule.span F {allColors F J}).mkQ = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.span F {allColors F J}).mkQ_surjective
  change Submodule.span F (Set.range (fun j : J => (Submodule.span F {allColors F J}).mkQ (Finsupp.single j 1))) = ⊤
  simpa only [Function.comp_def, Submodule.map_top, hr] using h

theorem wordTensor_span_eq_top : Submodule.span F (Set.range (wordTensor F I J)) = ⊤ := by
  exact PiTensorProduct.submodule_span_eq_top
    (g := fun (_ : I) (j : J) => colorClass F J j) (fun _ => colorClass_span_eq_top F J)

theorem colorTensorToWordQuotient_leftInverse :
    (colorTensorToWordQuotient F I J).comp (wordQuotientToColorTensor F I J) = LinearMap.id := by
  apply wordQuotient_ext
  intro w
  simp

theorem colorTensorToWordQuotient_rightInverse :
    (wordQuotientToColorTensor F I J).comp (colorTensorToWordQuotient F I J) = LinearMap.id := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (wordTensor_span_eq_top F I J)).mpr
  rintro ⟨_, ⟨w, rfl⟩⟩
  simp

/-- The presentation by coordinate color sums is canonically the literal
tensor product of the one-factor color quotient spaces. -/
def wordQuotientTensorEquiv : WordQuotient F I J ≃ₗ[F] ColorTensor F I J :=
  LinearEquiv.ofLinearMap (wordQuotientToColorTensor F I J) (colorTensorToWordQuotient F I J)
    (colorTensorToWordQuotient_rightInverse F I J) (colorTensorToWordQuotient_leftInverse F I J)

@[simp]
theorem wordQuotientTensorEquiv_wordClass (w : I → J) :
    wordQuotientTensorEquiv F I J (wordClass F I J w) = wordTensor F I J w :=
  wordQuotientToColorTensor_wordClass F I J w

@[simp]
theorem wordQuotientTensorEquiv_symm_wordTensor (w : I → J) :
    (wordQuotientTensorEquiv F I J).symm (wordTensor F I J w) = wordClass F I J w :=
  colorTensorToWordQuotient_wordTensor F I J w


end TensorPresentation
end AsymptoticSierksma
