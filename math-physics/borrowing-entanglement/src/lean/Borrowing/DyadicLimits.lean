module

public import Borrowing.ShellError
public import Borrowing.StrongConverse

@[expose] public section

/-! Doubling is optimal to first order. Tripling stays a fixed distance away. -/
noncomputable section
namespace Borrowing
open Real Filter Topology

def dyadic (k : ℕ) := rearrange (shells (Nat.succ_pos k))

theorem dyadic_rank_limit : Tendsto (fun k : ℕ => 2^(k+1) : ℕ → ℕ) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp (tendsto_add_atTop_nat 1)

theorem dyadic_upper (k : ℕ) :
    log (2^(k+1):ℕ) * copyError (dyadic k) 2 ≤ π*log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [dyadic,rearrange_copy,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  refine (mul_le_mul_of_nonneg_left (double_distance (Nat.succ_pos k)) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (a:=((k+1:ℕ):ℝ)) (by norm_num : (0:ℝ) ≤ 1))
    (shell_angle_pos (k+1)).le
  rw [shell_angle_end] at h
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h h2.le

theorem dyadic_double :
    Tendsto (fun k => log (2^(k+1):ℕ) * copyError (dyadic k) 2) atTop (𝓝 (π*log 2)) := by
  have hl : Tendsto (fun k => log (2^(k+1):ℕ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp dyadic_rank_limit)
  have hb : Tendsto (fun k => budget 2 / √(log (2^(k+1):ℕ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hl)
  have h := (tendsto_const_nhds (x:=π*log 2)).sub hb
  rw [sub_zero] at h
  refine h.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall dyadic_upper)
  filter_upwards [hl.eventually (eventually_ge_atTop 56)] with k hk
  have h1 := (borrowing_estimate 2 (2^(k+1)) hk (uniform 2)).1
  rw [uniform_entropy,Nat.cast_ofNat] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (best_le _ _ _) (by linarith))

theorem shell_limits :
    Tendsto (fun k => shellAngle (k+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => shellScale (k+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
        ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 1))
  refine ⟨tendsto_const_nhds.div_atTop h,?_⟩
  simpa only [sqrt_zero,shellScale] using ((tendsto_const_nhds (x:=2)).div_atTop h).sqrt

theorem lag_limits :
    Tendsto (fun k => lagOne (k+1)) atTop (𝓝 1) ∧
    Tendsto (fun k => lagTwo (k+1)) atTop (𝓝 1) := by
  obtain ⟨ha,hs⟩ := shell_limits
  have hc : Tendsto (fun k => cos (shellAngle (k+1))) atTop (𝓝 1) := by
    rw [← cos_zero]
    exact Real.continuous_cos.continuousAt.tendsto.comp ha
  have hw : Tendsto (fun k => shellWave (k+1) 1) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => sin (shellAngle (k+1))) atTop (𝓝 (sin 0)) :=
      Real.continuous_sin.continuousAt.tendsto.comp ha
    simpa only [shellWave,Nat.cast_one,one_mul,zero_mul] using hs.mul hh
  constructor
  · exact hc.congr' (Eventually.of_forall fun k => (first_lag (Nat.succ_pos k)).symm)
  have hb := ((tendsto_const_nhds (x:=2) |>.mul (hc.pow 2)).sub
    (tendsto_const_nhds (x:=1))).add (hw.pow 2)
  rw [show (2:ℝ)*1^2-1+0^2 = 1 by norm_num] at hb
  refine hb.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [second_lag (k:=k+1) (by omega),shell_symmetry]

theorem dyadic_overlap :
    Tendsto (fun k => overlap (dyadic k) (purePair 3) (uniform 3))
      atTop (𝓝 ((1+1/√2)/√3)) := by
  have h0 := (lag_limits.2.add (lag_limits.1.div_const (√2))).div_const (√3)
  have hb := (tendsto_const_nhds (x:=24)).mul (shell_limits.2.mul shell_limits.1)
  rw [zero_mul,mul_zero] at hb
  let f := fun k => overlap (dyadic k) (purePair 3) (uniform 3)
  let g := fun k => (lagTwo (k+1)+lagOne (k+1)/√2)/√3
  have hd : Tendsto (fun k => f k - g k) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [sub_zero,Real.norm_eq_abs,f,g,dyadic,overlap,rearrange_branch]
    exact sorted_third (by omega) (Nat.succ_pos k)
  have hf : (fun k => f k - g k + g k) = f := by funext k; ring
  have ht := hd.add (show Tendsto g _ _ from h0)
  rwa [hf,zero_add] at ht

def thirdLimit := √(2-(2+√2)/√3)

theorem third_limit_pos : 0 < thirdLimit := by
  apply sqrt_pos.mpr
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  have h : √2 < 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem dyadic_third : Tendsto (fun k => copyError (dyadic k) 3) atTop (𝓝 thirdLimit) := by
  have he {n} (w : Catalyst n) : √(2*(1-overlap w (purePair 3) (uniform 3))) = copyError w 3 := by
    rw [overlap_cost,sqrt_sq (cost_nonneg _ _ _)]
    rfl
  have h := (tendsto_const_nhds (x:=2) |>.mul
    ((tendsto_const_nhds (x:=1)).sub dyadic_overlap)).sqrt
  have ht : 2*(1-(1+1/√2)/√3) = 2-(2+√2)/√3 := by
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [ht] at h
  simpa only [he,thirdLimit] using h

theorem dyadic_obstruction : ¬ Tendsto (fun k => profileLoss (dyadic k)) atTop (𝓝 0) := by
  intro h
  have ht := copies_of_strong dyadic dyadic_rank_limit (fun k => rearrange_ordered _) h 3
  exact third_limit_pos.ne' (tendsto_nhds_unique dyadic_third ht)

end Borrowing
