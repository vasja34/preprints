module

public import Borrowing.Shift

@[expose] public section

/-! Translation of a squared profile has a modulus independent of the number of cells. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set Filter Topology
variable {n : ℕ} {f : ℝ → ℝ} {s t : ℝ}

theorem oscillation_nonnegative (f : ℝ → ℝ) (s : ℝ) : 0 ≤ shiftVariation f s :=
  integral_nonneg fun _ => abs_nonneg _

theorem oscillation_zero (f : ℝ → ℝ) : shiftVariation f 0 = 0 := by simp [shiftVariation]

theorem oscillation_even (f : ℝ → ℝ) (s : ℝ) : shiftVariation f (-s) = shiftVariation f s := by
  have h := integral_add_right_eq_self (μ:=volume) (fun x => |f x-f (x-s)|) s
  simp only [add_sub_cancel_right] at h
  unfold shiftVariation
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [sub_neg_eq_add,abs_sub_comm])

theorem oscillation_subadditive (hf : Integrable f) (s t : ℝ) :
    shiftVariation f (s+t) ≤ shiftVariation f s+shiftVariation f t := by
  have hs := (hf.sub (hf.comp_sub_right s)).abs
  have ht := (hf.sub (hf.comp_sub_right t)).abs.comp_sub_right s
  simp only [Pi.sub_apply] at hs ht
  unfold shiftVariation
  rw [← integral_sub_right_eq_self (fun x => |f x-f (x-t)|) s,
    ← integral_add hs ht]
  refine integral_mono (hf.sub (hf.comp_sub_right _)).abs (hs.add ht) (fun x => ?_)
  simp only [sub_add_eq_sub_sub]
  exact abs_sub_le _ _ _

theorem oscillation_nat (hf : Integrable f) (s : ℝ) (j : ℕ) :
    shiftVariation f (j*s) ≤ j*shiftVariation f s := by
  induction j with
  | zero => simp [oscillation_zero]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (oscillation_subadditive hf _ _).trans (add_le_add_left ih _)

theorem shift_lower (w : Catalyst n) (hw : Antitone w) (hs : 0 ≤ s) (x : ℝ) :
    exp (-s)*rankDensity w x ≤ rankDensity w (x-s) := by
  have ht := step_antitone w hw (show exp (x-s) ∈ Ioi (0:ℝ) from exp_pos _)
    (show exp x ∈ Ioi (0:ℝ) from exp_pos _) (exp_le_exp.mpr (by linarith))
  have he := pow_le_pow_left₀ (step_nonneg w.nonneg _) ht 2
  simp only [rankDensity,logLift,mul_pow,sq_sqrt (exp_pos _).le]
  rw [← mul_assoc,← exp_add,add_comm,← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem oscillation_positive (w : Catalyst n) (hw : Antitone w) (hs : 0 ≤ s) :
    shiftVariation (rankDensity w) s ≤ 2*s := by
  have hf : Integrable (rankDensity w) := lift_integrable w
  have ht : (∫ x, rankDensity w x) = 1 := (lift_total w).trans w.unit
  have hj := hf.comp_sub_right s
  have ha := hf.const_mul (2*exp (-s))
  have he : ∀ x, |rankDensity w x-rankDensity w (x-s)| ≤
      rankDensity w x + rankDensity w (x-s) - 2*exp (-s)*rankDensity w x := by
    intro x
    have hp : 0 ≤ rankDensity w x := sq_nonneg _
    have hd := mul_le_of_le_one_left hp (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    apply abs_le.mpr
    constructor <;> linarith only [hd,shift_lower w hw hs x]
  apply (integral_mono (hf.sub hj).abs ((hf.add hj).sub ha) he).trans
  simp only [Pi.sub_apply,Pi.add_apply]
  have hi : Integrable (fun x => rankDensity w x + rankDensity w (x-s)) := hf.add hj
  rw [integral_sub hi ha,integral_add hf hj,integral_const_mul,
    integral_sub_right_eq_self,ht]
  linarith only [add_one_le_exp (-s)]

theorem oscillation_uniform (w : Catalyst n) (hw : Antitone w) (s : ℝ) :
    shiftVariation (rankDensity w) s ≤ 2*|s| := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; exact oscillation_positive w hw hs
  rw [abs_of_nonpos hs,← oscillation_even]
  exact oscillation_positive w hw (neg_nonneg.mpr hs)

theorem near_translation (w : Catalyst n) (hw : Antitone w) (s t : ℝ) :
    shiftVariation (rankDensity w) s ≤ shiftVariation (rankDensity w) t+2*|s-t| := by
  have hf : Integrable (rankDensity w) := lift_integrable w
  conv_lhs => arg 2; rw [show s = t+(s-t) by ring]
  exact ((oscillation_subadditive hf t (s-t)).trans
      (add_le_add_right (oscillation_uniform w hw (s-t)) _))

end Borrowing
