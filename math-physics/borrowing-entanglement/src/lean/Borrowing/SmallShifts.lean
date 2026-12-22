module

public import Borrowing.TwoLogs

@[expose] public section

/-! Divide a long shift into doubling steps, small fixed steps, and a residual displacement. -/
noncomputable section
namespace Borrowing
open Real Set Filter Topology
variable {n : ℕ} {s t : ℝ} {w : Sequence}

theorem count_steps (v : Catalyst n) (hs : 0 ≤ s) (ht : 0 < t) :
    ∃ z, 0 ≤ z ∧ z < t ∧
    shiftVariation (rankDensity v) s ≤ s/t * shiftVariation (rankDensity v) t +
      shiftVariation (rankDensity v) z := by
  let j := ⌊s/t⌋₊
  have hj : (j:ℝ) ≤ s/t := Nat.floor_le (div_nonneg hs ht.le)
  have h1 := (le_div_iff₀ ht).mp hj
  have h2 := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (s/t))
  refine ⟨s-j*t,sub_nonneg.mpr h1,by dsimp [j]; linarith,?_⟩
  have ha := oscillation_subadditive (show MeasureTheory.Integrable (rankDensity v) MeasureTheory.volume
    from lift_integrable v) (j*t) (s-j*t)
  rw [add_sub_cancel] at ha
  exact ha.trans (add_le_add_left ((oscillation_nat (lift_integrable v) t j).trans
    (mul_le_mul_of_nonneg_right hj (oscillation_nonnegative _ _))) _)

theorem short_steps (hw : ∀ n, Antitone (w n))
    (hd : Dense (stableShifts w : Set ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ log 2 →
      shiftVariation (rankDensity (w n)) z ≤ ε := by
  obtain ⟨u,hu,h0,h1⟩ := hd.exists_between (show (0:ℝ) < ε/4 by positivity)
  have hh : Tendsto (fun n => shiftVariation (rankDensity (w n)) u) atTop (𝓝 0) := hu
  have ht := hh.const_mul (log 2/u)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn
  intro z hz hz'
  obtain ⟨a,ha,hb,hc⟩ := count_steps (w n) hz h0
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz' h0.le)
    (oscillation_nonnegative (rankDensity (w n)) u)
  linarith only [hc,h2,hn,oscillation_positive (w n) (hw n) ha,hb,h1]

theorem long_steps (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (h3 : Tendsto (fun n => copyError (w n) 3) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℝ, 0 ≤ z →
      shiftVariation (rankDensity (w n)) (log (n+1:ℕ)*z) ≤ 8*z+ε := by
  have hD := two_logs_dense _ (stable_copy hw (vanishing_copy h2)) (stable_copy hw h3)
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hu : π*log 2 < 4*log 2 := mul_lt_mul_of_pos_right pi_lt_four hl
  filter_upwards [short_steps hw hD he,h2.eventually (gt_mem_nhds hu)] with n hn ht
  intro z hz
  have hL := log_natCast_nonneg (n+1)
  obtain ⟨a,ha,hb,hc⟩ := count_steps (w n) (mul_nonneg hL hz) hl
  have hv := (oscillation_copy 2 (w n) (hw n))
  rw [Nat.cast_ofNat] at hv
  have h1 : log (n+1:ℕ)*shiftVariation (rankDensity (w n)) (log 2) ≤ 8*log 2 := by
    linarith only [mul_le_mul_of_nonneg_left hv hL,ht]
  have hx := mul_le_mul_of_nonneg_right h1 hz
  have hq : log (n+1:ℕ)*z/log 2*shiftVariation (rankDensity (w n)) (log 2) ≤ 8*z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]; linarith only [hx]
  exact hc.trans (add_le_add hq (hn a ha hb.le))

end Borrowing
