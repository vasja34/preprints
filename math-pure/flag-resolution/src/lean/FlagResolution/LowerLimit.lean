module

public import FlagResolution.Cap

/-! # Optimizing the asymptotic lower coefficient by the number of levels -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Design Filter Topology

def budget (D : ℕ) := ⌊2 * I^2 * (D:ℝ)⌋₊

def scale (D : ℕ) := size (budget D)/D

def coefficient (z : ℝ) (D : ℕ) :=
  (scale D - size (budget D)*best (budget D)) /
    (((6*z+1)*scale D - 1/D)*scale D)

theorem scale_limit : Tendsto scale atTop (𝓝 (2*I^2)) := by
  have x := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have t := x.const_add (2*I^2)
  rw [add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [eventually_gt_atTop 0] with D h
    rw [scale,le_div_iff₀ (by positivity : (0:ℝ) < D)]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with D h
    rw [scale,div_le_iff₀ (by positivity : (0:ℝ) < D),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem budget_limit : Tendsto budget atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by have := calibration_pos; positivity)

theorem coefficient_limit {z : ℝ} (p : 0 ≤ z) :
    Tendsto (coefficient z) atTop (𝓝 (1/(4*(6*z+1)*I^2))) := by
  have h := calibration_pos
  have x := scale_limit.sub (exact_limit.comp budget_limit)
  have w := ((scale_limit.const_mul (6*z+1)).sub
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)).mul scale_limit
  rw [sub_zero] at w
  convert x.div w (by positivity) using 2
  · rfl
  field_simp
  ring

theorem coefficient_le {z : ℝ} (p : 0 ≤ z) {D : ℕ} (d : 0 < D) (n : 0 < budget D)
    (ne : (attainable D z).Nonempty) :
    coefficient z D ≤ (D:ℝ)^2 * risk D z := by
  have k : (0:ℝ) < D := by exact_mod_cast d
  have s := size_pos (budget D)
  have m : 1 < size (budget D) := by
    unfold size
    have t : (0:ℝ) < budget D := by exact_mod_cast n
    linarith
  have w : 0 < (6*z+1)*size (budget D)-1 := by nlinarith
  rw [mul_comm ((D:ℝ)^2),← div_le_iff₀ (sq_pos_of_pos k)]
  apply le_csInf ne
  rintro ε ⟨P,e⟩
  have y := e.best_price (budget D)
  rw [coefficient,scale,← mul_div_assoc (6*z+1),← sub_div]
  rw [div_le_iff₀ (sq_pos_of_pos k),div_le_iff₀
    (mul_pos (div_pos w k) (div_pos s k))]
  field_simp at y ⊢
  linarith [mul_le_mul_of_nonneg_left y s.le]

end FlagResolution
