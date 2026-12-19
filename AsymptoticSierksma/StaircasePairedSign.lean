module
public import AsymptoticSierksma.StaircaseSigns
@[expose] public section
namespace AsymptoticSierksma

/-- Replace each factor step by its consecutive pair. -/
def pairedSteps {I : Type*} (l : List I) : List I := l.flatMap (fun i=>[i,i])

@[simp] theorem pairedSteps_nil {I : Type*} : pairedSteps ([] : List I)=[] := rfl
@[simp] theorem pairedSteps_cons {I : Type*} (i : I) (l : List I) :
    pairedSteps (i::l)=i::i::pairedSteps l := rfl

@[simp] theorem pairedSteps_length {I : Type*} (l : List I) :
    (pairedSteps l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]; omega

@[simp] theorem pairedSteps_countP {I : Type*} (f : I→Bool) (l : List I) :
    (pairedSteps l).countP f=2*l.countP f := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [pairedSteps_cons,List.countP_cons,ih]; split <;> omega

@[simp] theorem pairedSteps_count {I : Type*} [DecidableEq I] (i : I) (l : List I) :
    (pairedSteps l).count i=2*l.count i := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pairedSteps_cons,List.count_cons,ih]; split <;> omega

/-- Every original inversion becomes exactly four inversions in the paired word. -/
theorem pairedSteps_inversions {I : Type*} [LinearOrder I] (l : List I) :
    staircaseInversions (pairedSteps l)=4*staircaseInversions l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pairedSteps_cons,staircaseInversions,List.countP_cons,lt_self_iff_false,
      decide_false,Bool.false_eq_true,ite_false,pairedSteps_countP,ih]
    omega

/-- Paired staircase steps have positive product orientation. -/
theorem pairedSteps_sign {I : Type*} [LinearOrder I] (l : List I) :
    staircaseListSign (pairedSteps l)=1 := by
  rw [staircaseListSign,pairedSteps_inversions,pow_mul]
  norm_num

/-- Even prefixes retain whole pairs. -/
theorem pairedSteps_take {I : Type*} (l : List I) (j : ℕ) :
    (pairedSteps l).take (2*j)=pairedSteps (l.take j) := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp
    | cons i l =>
      simp only [pairedSteps_cons,Nat.mul_succ,List.take_succ_cons]
      change i::i::(pairedSteps l).take (2*j)=i::i::pairedSteps (l.take j)
      rw [ih]

/-- Prefix positions in a paired word are twice the original prefix positions. -/
theorem pairedSteps_prefix_count {I : Type*} [DecidableEq I] (l : List I) (j : ℕ) (i : I) :
    ((pairedSteps l).take (2*j)).count i=2*(l.take j).count i := by
  rw [pairedSteps_take,pairedSteps_count]

end AsymptoticSierksma
