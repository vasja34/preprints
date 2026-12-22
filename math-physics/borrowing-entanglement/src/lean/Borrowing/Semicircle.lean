module

public import Borrowing.ProbeEquation

@[expose] public section

/-! The recurrence for the limiting moments holds with no hypothesis on subsequences. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m n : ℕ} {r p : Spectrum m} {w : Sequence}

theorem signed_pos (hg : 0 < gap r p) : signedRate r p ≠ 0 :=
  abs_pos.mp (by rw [abs_signed]; positivity)

theorem stein_limit (hg : 0 < gap r p) (h : optimalAt w r p) (k : ℕ) :
    Tendsto (fun n => stein (margin (n+1)) (w n) k) atTop (𝓝 0) := by
  let P := signedRate r p
  obtain ⟨C,hC⟩ := phase_probes k
  have hh := aligned hg h
  have hu : Tendsto (fun n => probeBound m k P C (scaledError w r p n)) atTop
      (𝓝 (probeBound m k P C (π*gap r p))) := by
    unfold optimalAt at h
    unfold probeBound
    exact ((((h.pow 2).const_mul 9).const_add _).add (h.const_mul _)).add_const _
  have ht := (hu.div_atTop margin_limit).add (hh.const_mul 2)
  rw [mul_zero,add_zero] at ht
  have hv : Tendsto (fun n => P*stein (margin (n+1)) (w n) k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun n => norm_nonneg _)
    filter_upwards [margin_limit.eventually (eventually_ge_atTop 4)] with n hb
    rw [Real.norm_eq_abs]
    exact stein_estimate hC hb (Nat.succ_pos _) (margin_sq _) (w n) r p
  simpa only [mul_div_cancel_left₀ _ (signed_pos hg),zero_div,P] using hv.div_const P

theorem trig_limit (hg : 0 < gap r p) (h : optimalAt w r p)
    (J : ℕ → ℝ) (hJ : J 0 = 1)
    (hrec : ∀ k : ℕ, ((k:ℝ)+3)*J (k+1) = k*J (k-1)) (k : ℕ) :
    Tendsto (fun n => trigMoment (margin (n+1)) (w n) k) atTop (𝓝 (J k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _|k
    · simp only [trigMoment,mean,pow_zero,mul_one,Catalyst.unit,hJ]
      exact tendsto_const_nhds
    have h0 := ih (k-1) (by omega)
    have hh := (stein_limit hg h k).add (h0.const_mul (k:ℝ))
    simp only [stein,sub_add_cancel,zero_add,← hrec k] at hh
    have hp : (k:ℝ)+3 ≠ 0 := by positivity
    simpa only [mul_div_cancel_left₀ _ hp] using hh.div_const ((k:ℝ)+3)

end Borrowing
