module

public import Borrowing.RankCells

@[expose] public section

/-! Exact real-line integration of the step lists and their log-coordinate images. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set
variable {n : ℕ}

theorem volume_cell (i : ℕ) : volume.real (rankCell i) = 1 := by
  rw [rankCell,volume_real_Ioc,add_sub_cancel_left,max_eq_left zero_le_one]

theorem cell_measurable (i : ℕ) : MeasurableSet (rankCell i) := measurableSet_Ioc

theorem cell_integrable (i : ℕ) (a : ℝ) :
    Integrable ((rankCell i).indicator (fun _ => a)) := by
  rw [integrable_indicator_iff (cell_measurable i)]
  unfold rankCell
  exact integrableOn_const

theorem step_integrable (u : Fin n → ℝ) : Integrable (cellStep u) := by
  rw [funext (cell_expand u)]
  exact integrable_finsetSum _ fun i _ => cell_integrable _ _

theorem step_measurable (u : Fin n → ℝ) : Measurable (cellStep u) := by
  rw [funext (cell_expand u)]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (cell_measurable _)

theorem step_total (u : Fin n → ℝ) : (∫ x, cellStep u x) = ∑ i, u i := by
  rw [funext (cell_expand u),integral_finsetSum _ (fun i _ => cell_integrable _ _)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (cell_measurable _),setIntegral_const,volume_cell,one_smul]

theorem step_positive_total (u : Fin n → ℝ) :
    (∫ x in Ioi (0:ℝ), cellStep u x) = ∑ i, u i := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,step_total]
  intro x hx
  exact ite_eq_right (show ¬0 < x from hx)

def logLift (u : Fin n → ℝ) (x : ℝ) := √(exp x)*cellStep u (exp x)

theorem lift_measurable (u : Fin n → ℝ) : Measurable (logLift u) :=
  continuous_exp.sqrt.measurable.mul ((step_measurable u).comp continuous_exp.measurable)

theorem lift_sq (u : Fin n → ℝ) :
    (fun x => logLift u x ^ 2) = (fun x => exp x • cellStep (fun i => u i^2) (exp x)) := by
  funext x
  rw [logLift,step_apply u (fun t => t^2) (by norm_num),mul_pow,sq_sqrt (exp_pos x).le,smul_eq_mul]

theorem lift_integrable (u : Fin n → ℝ) : Integrable (fun x => logLift u x ^ 2) := by
  rw [lift_sq,integrable_comp_exp]
  exact (step_integrable _).integrableOn

theorem lift_total (u : Fin n → ℝ) :
    (∫ x, logLift u x ^ 2) = ∑ i, u i^2 := by
  change (∫ x, (fun t => logLift u t ^ 2) x) = _
  rw [lift_sq,integral_comp_exp,step_positive_total]

theorem lift_sub (u v : Fin n → ℝ) :
    logLift (fun i => u i-v i) = fun x => logLift u x-logLift v x := by
  funext x
  simp only [logLift,step_sub,mul_sub]

end Borrowing
