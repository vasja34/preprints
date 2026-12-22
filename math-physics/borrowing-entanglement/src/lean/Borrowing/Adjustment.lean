module

public import Borrowing.Corners

@[expose] public section

/-! Conservation of length and of the local allocation rates. -/
noncomputable section
namespace Borrowing
open Real Filter Finset MeasureTheory
variable {m : ℕ} {p : Spectrum m}

def regularPoint (u : Fin m → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ j, DifferentiableAt ℝ (u j) t ∧ |u j t| + |deriv (u j) t| ≤ 1/2

structure Adjustment (p : Spectrum m) where
  u : Fin m → ℝ → ℝ
  continuous : ∀ j, Continuous (u j)
  small : ∀ j t, |u j t| ≤ 1/2
  centered : ∀ t, ∑ j, p j * u j t = 0
  regular : ∀ᶠ t in cofinite, regularPoint u t

variable (U : Adjustment p)

theorem centered_speed {t : ℝ} (ht : regularPoint U.u t) :
    ∑ j, p j * deriv (U.u j) t = 0 := by
  have hd : HasDerivAt (fun x => ∑ j, p j*U.u j x) (∑ j, p j*deriv (U.u j) t) t :=
    HasDerivAt.fun_sum fun j _ => (ht j).1.hasDerivAt.const_mul _
  simp_rw [U.centered] at hd
  exact hd.unique (hasDerivAt_const t 0)

open scoped Classical in
def localShare (j : Fin m) (t : ℝ) :=
  if regularPoint U.u t then p j * (1+U.u j t+deriv (U.u j) t) else p j

theorem share_limits (j : Fin m) (t : ℝ) :
    p j/2 ≤ localShare U j t ∧ localShare U j t ≤ 3/2 * p j := by
  unfold localShare
  split
  next h =>
    have hb := (abs_le.mp ((abs_add_le _ _).trans (h j).2))
    have hl := mul_le_mul_of_nonneg_left hb.1 (p.nonneg j)
    have hu := mul_le_mul_of_nonneg_left hb.2 (p.nonneg j)
    constructor <;> linarith only [hl,hu]
  constructor <;> linarith only [p.nonneg j]

theorem share_unit (t : ℝ) : ∑ j, localShare U j t = 1 := by
  by_cases h : regularPoint U.u t
  · simp only [localShare,ite_eq_left h,mul_add,mul_one,sum_add_distrib,p.unit,
      U.centered,centered_speed U h,add_zero]
  simp only [localShare,ite_eq_right h,p.unit]

theorem measurable_share (j : Fin m) : Measurable (localShare U j) := by
  have h : MeasurableSet {t | regularPoint U.u t} :=
    by
      rw [← compl_compl {t | regularPoint U.u t}]
      exact (eventually_cofinite.mp U.regular).measurableSet.compl
  exact Measurable.ite h (((measurable_const.add (U.continuous j).measurable).add
    (measurable_deriv _)).const_mul (p j)) measurable_const

def logPosition (j : Fin m) (t : ℝ) := p j*exp t*(1+U.u j t)

theorem log_position_continuous (j : Fin m) : Continuous (logPosition U j) :=
  (continuous_const.mul continuous_exp).mul (continuous_const.add (U.continuous j))

theorem log_position_slope (j : Fin m) {t : ℝ} (ht : regularPoint U.u t) :
    HasDerivAt (logPosition U j) (exp t * localShare U j t) t := by
  rw [localShare,ite_eq_left ht]
  convert ((hasDerivAt_exp t).const_mul (p j)).mul ((ht j).1.hasDerivAt.const_add 1) using 1
  · rfl
  ring

theorem position_total (t : ℝ) : ∑ j, logPosition U j t = exp t := by
  simp only [logPosition,mul_add,mul_one,sum_add_distrib,← sum_mul,p.unit,one_mul]
  have he (i : Fin m) : p i * exp t * U.u i t = exp t * (p i * U.u i t) := by ring
  simp only [he,← mul_sum,U.centered,mul_zero,add_zero]

end Borrowing
