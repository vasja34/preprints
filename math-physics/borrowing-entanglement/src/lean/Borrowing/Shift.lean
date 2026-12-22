module

public import Borrowing.StepIntegral
public import Borrowing.Euclidean

@[expose] public section

/-! Exact translation identity and a consequence for the squared profiles. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set Finset
variable {n q : ℕ}

def copyError (w : Catalyst n) (q : ℕ) [NeZero q] :=
  cost w (purePair q) (uniform q)

theorem lift_pure [NeZero q] (w : Catalyst n) (hw : Antitone w) :
    logLift (branch w (purePair q)) = logLift w := by
  funext x
  simp only [logLift,cellStep,expanded_pure w hw]

theorem lift_uniform [NeZero q] (w : Catalyst n) (hw : Antitone w) :
    logLift (branch w (uniform q)) = fun x => logLift w (x-log q) := by
  funext x
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : (0:ℝ) < q := by positivity
  unfold logLift cellStep
  rw [ite_eq_left (exp_pos _),ite_eq_left (exp_pos _),expanded_uniform w hw,
    exp_sub,exp_log hp,index_div (exp_pos _) hq,sqrt_div (exp_pos _).le]
  ring

theorem copy_shift (q : ℕ) [NeZero q] (w : Catalyst n) (hw : Antitone w) :
    Integrable (fun x => (logLift w x-logLift w (x-log q))^2) ∧
    (∫ x, (logLift w x-logLift w (x-log q))^2) = copyError w q ^ 2 := by
  let u := branch w (purePair q)
  let v := branch w (uniform q)
  have he : logLift (fun i => u i-v i) = fun x => logLift w x-logLift w (x-log q) := by
    rw [lift_sub]
    simp only [u,v,lift_pure w hw,lift_uniform w hw]
  have h1 := lift_integrable (fun i => u i-v i)
  have h2 := lift_total (fun i => u i-v i)
  rw [he] at h1 h2
  rw [copyError,squared_cost]
  exact ⟨h1,h2⟩

theorem square_distance (u v : Fin n → ℝ) (hu : ∑ i, u i^2 = 1) (hv : ∑ i, v i^2 = 1) :
    ∑ i, |u i^2-v i^2| ≤ 2*lengthOf (fun i => u i-v i) := by
  have he : ∀ i, |u i^2-v i^2| = |u i+v i| * |u i-v i| := fun i => by
    rw [sq_sub_sq,abs_mul]
  simp only [he]
  apply (le_abs_self _).trans
  apply (length_cauchy (fun i => |u i+v i|) (fun i => |u i-v i|)).trans
  have ht (f : Fin n → ℝ) : lengthOf (fun i => |f i|) = lengthOf f := by
    simp only [lengthOf,sq_abs]
  rw [ht (fun i => u i+v i),ht (fun i => u i-v i)]
  apply mul_le_mul_of_nonneg_right _ (length_nonneg _)
  have hh := length_add u v
  have hu' : lengthOf u = 1 := by rw [lengthOf,hu,sqrt_one]
  have hv' : lengthOf v = 1 := by rw [lengthOf,hv,sqrt_one]
  linarith

def shiftVariation (f : ℝ → ℝ) (s : ℝ) := ∫ x, |f x-f (x-s)|

def rankDensity (w : Catalyst n) (x : ℝ) := logLift w x ^ 2

theorem lift_difference (u v : Fin n → ℝ) :
    (∫ x, |logLift u x^2-logLift v x^2|) = ∑ i, |u i^2-v i^2| := by
  have he : (fun x => |logLift u x^2-logLift v x^2|) =
      fun x => exp x • cellStep (fun i => |u i^2-v i^2|) (exp x) := by
    funext x
    rw [step_apply (fun i => u i^2-v i^2) abs abs_zero,step_sub,
      step_apply u (fun t => t^2) (by norm_num),step_apply v (fun t => t^2) (by norm_num)]
    simp only [logLift,mul_pow,sq_sqrt (exp_pos x).le,← mul_sub,abs_mul,
      abs_of_pos (exp_pos _),smul_eq_mul]
  rw [he,integral_comp_exp,step_positive_total]

theorem oscillation_copy (q : ℕ) [NeZero q] (w : Catalyst n) (hw : Antitone w) :
    shiftVariation (rankDensity w) (log q) ≤ 2*copyError w q := by
  have he := lift_difference (branch w (purePair q)) (branch w (uniform q))
  rw [lift_pure w hw,lift_uniform w hw] at he
  exact he.le.trans (square_distance _ _ (branch_unit w _) (branch_unit w _))

end Borrowing
