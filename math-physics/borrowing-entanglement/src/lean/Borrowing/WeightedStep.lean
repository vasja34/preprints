module

public import Borrowing.CellEntropy

@[expose] public section

/-! Integration on the normalized log axis, disintegrated into the original unit cells. -/
noncomputable section
namespace Borrowing
open Real Set MeasureTheory Filter Finset
variable {n : ℕ} {f : ℝ → ℝ} {B : ℝ}

theorem weighted_step (u : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : ∀ i : Fin n, IntegrableOn f (rankCell i)) :
    (∫ t in Ioi (0:ℝ), cellStep u t * f t) =
      ∑ i : Fin n, u i * ∫ t in rankCell i, f t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro t ht
    rw [cellStep,ite_eq_right (show ¬0 < t from ht),zero_mul])]
  have he (t : ℝ) : cellStep u t*f t =
      ∑ i : Fin n, (rankCell i).indicator (fun t => u i*f t) t := by
    simp only [cell_expand,sum_mul,indicator_mul_left]
  have ht (i : Fin n) : Integrable ((rankCell i).indicator (fun t => u i*f t)) :=
    (integrable_indicator_iff (cell_measurable _)).mpr ((hf i).const_mul _)
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => ht i)]
  exact sum_congr rfl fun i _ => by rw [integral_indicator (cell_measurable _),integral_const_mul]

theorem cell_test_integrable (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (L : ℝ) (i : ℕ) : IntegrableOn (fun t => f (log t/L)) (rankCell i) := by
  have he : Measurable (fun t => f (log t/L)) :=
    hf.measurable.comp (measurable_id.log.div_const _)
  have h : IntegrableOn (fun _ => B) (rankCell i) := by unfold rankCell; exact integrableOn_const
  exact Integrable.mono' h he.aestronglyMeasurable (Eventually.of_forall fun x =>
    (norm_eq_abs _).le.trans (hb _))

theorem weighted_rank (w : Catalyst n) (hl : 0 < log n)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, scaledRank w x*f x) =
      ∑ i : Fin n, w i^2 * ∫ t in rankCell i, f (log t/log n) := by
  let g := fun t => cellStep (fun i => w i^2) t * f (log t/log n)
  let h := fun t => exp t • g (exp t)
  have he : (fun x => scaledRank w x*f x) = fun x => log n*h (log n*x) := by
    funext x
    dsimp only [h,g]
    rw [scaled_at,rankDensity,logLift,mul_pow,sq_sqrt (exp_pos _).le,
      step_apply w (fun z => z^2) (by norm_num),log_exp,mul_div_cancel_left₀ _ hl.ne',smul_eq_mul]
    ring
  rw [he,rescale_integral h hl,show (∫ t, h t) = ∫ t in Ioi (0:ℝ), g t from integral_comp_exp g]
  exact weighted_step _ _ (fun i => cell_test_integrable hf hb _ i)

end Borrowing
