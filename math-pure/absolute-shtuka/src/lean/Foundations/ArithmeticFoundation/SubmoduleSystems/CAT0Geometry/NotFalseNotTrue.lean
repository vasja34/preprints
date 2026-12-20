-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X]

def distNotFalseNotTrue {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def distUpdate {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def consNotFalseNotTrue {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem cons_in_proof_not_false_not_true (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_identity_not_false_not_true (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem cons_identity_not_false_not_true (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem dist_gt_not_false_not_true (x : (Fin (q + 1) → Bool) → X) : distNotFalseNotTrue x = ∑ s : Fin q → Bool,
    (dist (consNotFalseNotTrue x true s) (consNotFalseNotTrue x false fun i => !s i) ^ 2 +
      dist (consNotFalseNotTrue x false s) (consNotFalseNotTrue x true fun i => !s i) ^ 2) := by
  simp only [distNotFalseNotTrue, cons_in_proof_not_false_not_true, cons_identity_not_false_not_true, consNotFalseNotTrue, Bool.not_true, Bool.not_false]

theorem dist_update_identity (x : (Fin (q + 1) → Bool) → X) : distUpdate x = distUpdate (consNotFalseNotTrue x true) +
    distUpdate (consNotFalseNotTrue x false) + 2 * ∑ s, dist (consNotFalseNotTrue x true s) (consNotFalseNotTrue x false s) ^ 2 := by
  simp only [distUpdate, cons_in_proof_not_false_not_true, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, consNotFalseNotTrue, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [IsCompleteCAT0 X]

theorem dist_bound_not_false_not_true (x : (Fin (q + 1) → Bool) → X) : distNotFalseNotTrue x ≤ distNotFalseNotTrue (consNotFalseNotTrue x true) +
    distNotFalseNotTrue (consNotFalseNotTrue x false) + 2 * ∑ s, dist (consNotFalseNotTrue x true s) (consNotFalseNotTrue x false s) ^ 2 := by
  have flip := sum_identity_not_false_not_true fun s => dist (consNotFalseNotTrue x true s) (consNotFalseNotTrue x false s) ^ 2
  rw [dist_gt_not_false_not_true, two_mul]
  nth_rewrite 1 [← flip]
  simp only [distNotFalseNotTrue, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := dist_bound_tensor_valuation (consNotFalseNotTrue x true s) (consNotFalseNotTrue x false s) (consNotFalseNotTrue x false fun i => !s i)
    (consNotFalseNotTrue x true fun i => !s i)
  rw [dist_comm (consNotFalseNotTrue x false fun i => !s i), dist_comm (consNotFalseNotTrue x true fun i => !s i) (consNotFalseNotTrue x true s)]
    at four
  linarith

theorem dist_le_dist_update (x : (Fin q → Bool) → X) : distNotFalseNotTrue x ≤ distUpdate x := by
  induction q with
  | zero =>
    have statement_eq_proof_type (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [distNotFalseNotTrue, distUpdate, statement_eq_proof_type]
  | succ q ih =>
    have step := dist_bound_not_false_not_true x
    rw [dist_update_identity]
    linarith [ih (consNotFalseNotTrue x true), ih (consNotFalseNotTrue x false)]

end IsCompleteCAT0
end ArithmeticProofFramework
