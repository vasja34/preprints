import SplitArithmetic.Ladder

/-! Eliminate exactly the internal names, then certify the stationary
image. The input m can be zero. -/
namespace SplitArithmetic.Ladder
open Matrix

variable {m : ℕ}

def readName (i : Name m) := project (child m) (piece i)

theorem beam_value (j : ℕ) (h : j ≤ m) :
    readName (beam j h) = ((j : ℤ)+1) • readName (base : Name m) := by
  induction j with
  | zero => simp [base]
  | succ j ih =>
    have e : readName (beam (j+1) h) =
        readName (base : Name m) + readName (beam j (by omega)) := fork_relation (rule m) _
    rw [e, ih, Nat.cast_succ]
    simp only [add_smul, one_smul]
    abel

theorem chart (m : ℕ) : Chart (child m) (q m) := by
  apply chart_by_columns (piece (first 2) - piece base) (piece base)
  · rw [map_sub, weights_single, weights_single]
    ext <;> simp [value, right, first, base, beam]
  · rw [weights_single]
    ext <;> simp [value, up, base, beam]
  · exact fork_respects (value m) (rules_hold m)
  intro i
  let f := fun k => readName (first k : Name m)
  let d := readName (base : Name m)
  have ax : f 0 = f 0 + f 3 := fork_relation (rule m) (first 0)
  have cy : f 2 = f 2 + f 4 := fork_relation (rule m) (first 2)
  have x : f 3 = 0 := add_left_cancel (ax.symm.trans (add_zero _).symm)
  have y : f 4 = 0 := add_left_cancel (cy.symm.trans (add_zero _).symm)
  have v : f 3 = f 0 + f 2 := fork_relation (rule m) (first 3)
  have t : f 4 = f 1 + readName (tip m) := fork_relation (rule m) (first 4)
  have a : f 0 = -f 2 := eq_neg_of_add_eq_zero_left (v.symm.trans x)
  have b : f 1 = -(((m : ℤ)+1) • d) :=
    eq_neg_of_add_eq_zero_left (by rw [← show readName (tip m) = ((m : ℤ)+1) • d
      from beam_value m le_rfl, ← t, y])
  rw [weights_single, map_sub]
  change readName i = (value m i).1 • (f 2 - d) + (value m i).2 • d
  rcases i with i | ⟨j,hj⟩
  · change f i = _
    fin_cases i <;> simp [value, x, y, a, b, add_smul, sub_smul] <;> abel
  change readName (beam j (by omega)) = _
  rw [beam_value]
  simp [value, d]

theorem frame (m : ℕ) : Frame (child m) (q m) m := by
  have a := twins (r := rule m) (i := first 0) (j := first 1) (k := first 3) (value m) rfl rfl
  have c := twins (r := rule m) (i := first 2) (j := base) (k := first 4) (value m) rfl rfl
  have h : mark (child m) (q m) right := by
    convert c using 1
    ext <;> simp [right, value, base, beam, first]
  refine certify (chart m) (Int.natCast_nonneg _) h ?_ (row_test m)
  have g := combine_mark h a
  have e : right + (value m (first 0) - value m (first 1)) = (0,(m:ℤ)) := by
    ext <;> simp [value, first, right]
    ring
  rw [e] at g
  exact g

theorem realize (m : ℕ) : Sheet (child m) ∧ Frame (child m) (q m) m ∧
    ∀ T, Strict (child m) (q m) (act T) ↔ permitted m T :=
  ⟨sheet m, frame m, action_test (sheet m) (frame m)⟩

end SplitArithmetic.Ladder
