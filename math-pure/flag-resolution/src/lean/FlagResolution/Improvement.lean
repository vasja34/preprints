module

public import FlagResolution.Width

/-! # Strict improvement on one resolution and the resulting minimax bound -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Filter Topology Design

theorem prefactor_limit :
    Tendsto (fun D : ℕ => (D:ℝ)^2 * prefactor (resolution (start D))) atTop (𝓝 (2*peak)) := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2
  have k := (tendsto_const_nhds (x := peak)).div
    ((start_limit.const_mul 2).mul (start_limit.sub e)) (by norm_num)
  rw [show peak/(2*(1/2)*(1/2-0)) = 2*peak by ring] at k
  apply k.congr
  intro D
  simp only [Pi.div_apply,prefactor]
  rw [← sub_div,← mul_div_assoc (2:ℝ),div_mul_div_comm,div_div_eq_mul_div,mul_comm peak,
    ← pow_two,mul_div_assoc]

theorem price_limit :
    Tendsto (fun D : ℕ => (D:ℝ)^2 * price D) atTop (𝓝 (21*peak/16)) := by
  have l := prefactor_limit.mul ((width_limit.const_div_atTop (1/96)).const_add (21/32))
  rw [show 2*peak*(21/32+0) = 21*peak/16 by ring] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 6] with D h
  have w : (↑(width D - 1) : ℝ) + 1 = width D := by
    exact_mod_cast Nat.sub_add_cancel (width_pos h)
  rw [price,allowance_formula,w,div_div,mul_assoc]

theorem strict_gain (K : Type) [Field K] :
    ∀ᶠ D in atTop, Fit (blend K (start D) (width D-1)) D 0 (price D) ∧
      price D < uniformError K D := by
  have lt : 21*peak/16 < 4*peak/3 := by linarith [peak_pos]
  filter_upwards [eventually_ge_atTop 6,price_limit.eventually_lt (uniform_limit K) lt] with D h p
  exact ⟨choice h K le_rfl,lt_of_mul_lt_mul_left p (sq_nonneg _)⟩

theorem improved {z : ℝ} (p : 0 ≤ z) :
    1/(4*(6*z+1)*I^2) ≤ liminf (normalized z) atTop ∧
    liminf (normalized z) atTop ≤ limsup (normalized z) atTop ∧
    limsup (normalized z) atTop ≤ 21*peak/16 ∧ 21*peak/16 < 4*peak/3 := by
  have l : coefficient z ≤ᶠ[atTop] normalized z := by
    filter_upwards [eventually_ge_atTop 6,budget_limit.eventually (eventually_gt_atTop 0)]
      with D hd hb
    exact coefficient_le p (by omega) hb (exists_fit hd p)
  have e : normalized z ≤ᶠ[atTop] fun D : ℕ => (D:ℝ)^2 * price D := by
    filter_upwards [eventually_ge_atTop 6] with D h
    exact mul_le_mul_of_nonneg_left (risk_le (choice h ℚ p)) (sq_nonneg _)
  have b := (coefficient_limit p).isBoundedUnder_ge.mono_ge l
  have r := limsup_le_limsup e b.isCoboundedUnder_le price_limit.isBoundedUnder_le
  rw [price_limit.limsup_eq] at r
  exact ⟨(rates p).1,(rates p).2.1,r,by linarith [peak_pos]⟩

end FlagResolution.Phase
