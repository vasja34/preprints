module
public import Calibration.Returns
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section
noncomputable section
namespace Calibration
open MeasureTheory Real Set

def lastTime (k h : ℝ) := sSup {t : ℝ | h ≤ if t ≤ k then log 2 else 0}

theorem binary_time (k : ℝ) {h : ℝ} (hh : h ∈ Ioc 0 (log 2)) :
    lastTime k h = k := by
  have hs : {t : ℝ | h ≤ if t ≤ k then log 2 else 0} = Iic k := by
    ext t
    by_cases ht : t ≤ k <;> simp [ht,hh.2,not_le.mpr hh.1]
  rw [lastTime,hs,csSup_Iic]

def binaryDist (k l : ℝ) :=
  √(∫ h in Ioc 0 (log 2), (lastTime k h - lastTime l h)^2)

theorem binary_distance (k l : ℝ) :
    binaryDist k l = |k-l| * √(log 2) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he : (∫ h in Ioc 0 (log 2), (lastTime k h - lastTime l h)^2) =
      ∫ _h in Ioc 0 (log 2), (k-l)^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [binary_time _ hx,binary_time _ hx]
  rw [binaryDist,he,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hp.le,
    smul_eq_mul,sqrt_mul hp.le,sqrt_sq_eq_abs,mul_comm]

def standard (D : ℝ → ℝ → ℝ) (a : ℝ) := (2*D 1 (1+a))/(2*D 1 2)

theorem binary_standard {a : ℝ} (ha : 0 ≤ a) : standard binaryDist a = a := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  rw [standard,binary_distance,binary_distance,show 1-(1+a) = -a by ring,
    abs_neg,abs_of_nonneg ha,show (1:ℝ)-2 = -1 by ring,abs_neg,abs_one]
  field_simp

theorem binary_calibration {N : ℕ} {e : ℝ} (hn : 0 < N) (he : 0 ≤ e) (ht : e ≤ 1/2) :
    standard binaryDist 1 = 1 ∧
    max (1/(N:ℝ)) (√e/(4*π)) ≤ value (standard binaryDist (√2)) N e ∧
      value (standard binaryDist (√2)) N e ≤ 18/(N+2:ℝ) + 9*√e := by
  rw [binary_standard zero_le_one,binary_standard (sqrt_nonneg 2)]
  exact ⟨rfl,minimax hn he ht⟩

end Calibration
