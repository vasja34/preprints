module

public import Borrowing.Positions

@[expose] public section

/-! Pull back from logarithmic time to the positive rank ray. -/
noncomputable section
namespace Borrowing
open MeasureTheory Set Filter Real
variable {m : ℕ} {p : Spectrum m} (U : Adjustment p)

def allocated : Allocation p where
  weights := {
    rate := fun j s => localShare U j (log s)
    nonneg := fun j s => (div_nonneg (p.nonneg j) (by norm_num : (0:ℝ) ≤ 2)).trans (share_limits U j (log s)).1
    unit := fun s => share_unit U (log s)
    measurable := fun j => (measurable_share U j).comp measurable_log
  }
  pos j s := logPosition U j (log s)
  measurable j := (log_position_continuous U j).measurable.comp measurable_log
  absent j h s := by simp [localShare,h]
  marginal j hp f hf := by
    have h := log_marginal U j hp f hf
    let g := fun s => localShare U j (log s) * f (logPosition U j (log s))
    have he : (fun t => exp t • g (exp t)) =
        fun t => exp t * localShare U j t * f (logPosition U j t) := by
      funext t
      simp only [g,log_exp,smul_eq_mul,mul_assoc]
    change IntegrableOn g (Ioi 0) ∧ (∫ s in Ioi 0, g s) = _
    rw [← integrable_comp_exp,← integral_comp_exp,he]
    exact h

theorem allocation_rate (j : Fin m) (s : ℝ) :
    p j/2 ≤ (allocated U).weights.rate j s ∧
      (allocated U).weights.rate j s ≤ 3/2 * p j := share_limits U j (log s)

theorem allocation_value (j : Fin m) {s : ℝ} (hs : 0 < s) :
    (allocated U).pos j s = p j*s*(1+U.u j (log s)) := by
  change logPosition U j (log s) = _
  rw [logPosition,exp_log hs]

theorem allocation_unit {s : ℝ} (hs : 0 < s) : ∑ j, (allocated U).pos j s = s :=
  (position_total U (log s)).trans (exp_log hs)

theorem allocation_derivative :
    ∀ᵐ s ∂ray, ∀ j, HasDerivAt ((allocated U).pos j) ((allocated U).weights.rate j s) s := by
  have he := ((eventually_cofinite.mp U.regular).image exp).measure_zero volume
  have h : ∀ᵐ s ∂volume, s ∉ exp '' {t | ¬ regularPoint U.u t} := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using he
  rw [ray,ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h] with s hs hpos j
  change 0 < s at hpos
  have ht : regularPoint U.u (log s) := by
    by_contra hn
    exact hs ⟨log s,hn,exp_log hpos⟩
  have hd := (log_position_slope U j ht).comp s (hasDerivAt_log hpos.ne')
  rw [exp_log hpos,mul_right_comm,mul_inv_cancel₀ hpos.ne',one_mul] at hd
  exact hd

theorem allocation_increasing (j : Fin m) (hj : 0 < p j) :
    StrictMonoOn ((allocated U).pos j) (Ioi 0) :=
  fun _ hx _ _ h => position_strict U j hj (log_lt_log hx h)

theorem allocation_bijection (j : Fin m) (hj : 0 < p j) :
    BijOn ((allocated U).pos j) (Ioi 0) (Ioi 0) := by
  have hr := position_range U j hj
  refine ⟨fun x _ => ?_,(allocation_increasing U j hj).injOn,?_⟩
  · rw [← hr]
    exact ⟨log x,rfl⟩
  intro y hy
  rw [← hr] at hy
  obtain ⟨t,rfl⟩ := hy
  refine ⟨exp t,exp_pos t,?_⟩
  change logPosition U j (log (exp t)) = _
  rw [log_exp]

theorem allocation_increments (j : Fin m) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    p j/2*(y-x) ≤ (allocated U).pos j y-(allocated U).pos j x ∧
      (allocated U).pos j y-(allocated U).pos j x ≤ 3/2*p j*(y-x) := by
  have hh := position_secant U j (log_le_log hx h)
  rw [exp_log hx,exp_log (hx.trans_le h)] at hh
  exact hh

end Borrowing
