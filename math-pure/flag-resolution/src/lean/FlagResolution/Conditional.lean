module

public import FlagResolution.Truncation

/-! # The conditional three-cut error as a function of the radius -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Scores

def shift (m : ℕ) (s r : ℝ) := (m:ℝ)*(s/r-1)

variable {r a b c : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m)
  (x : |a| < r) (y : |b| < r) (z : |c| < r)

theorem shift_eq (hr : 0 < r) (m : ℕ) (x : |a| < r) (y : |b| < r) (z : |c| < r) :
    2*(m:ℝ)*(ramp r a+ramp r b+ramp r c-2) = shift m (-(a+b+c)) r := by
  rw [ramp_mid hr (abs_lt.mp x).1.le (abs_lt.mp x).2.le,
    ramp_mid hr (abs_lt.mp y).1.le (abs_lt.mp y).2.le,
    ramp_mid hr (abs_lt.mp z).1.le (abs_lt.mp z).2.le]
  unfold line shift
  field_simp
  ring

theorem average_eq :
    let i := bit hr hm x
    let j := bit hr hm y
    let k := bit hr hm z
    Bit.average (i.offset j k) i j k = shift m (-(a+b+c)) r := by
  rw [← shift_eq hr m x y z]
  simp only [Bit.average,Bit.offset,bit,bucket]
  push_cast
  linarith [ramp_units hr hm x,ramp_units hr hm y,ramp_units hr hm z]

theorem sample_sum {u : Space m} (hu : valid u) :
    let i := bit hr hm x
    let j := bit hr hm y
    let k := bit hr hm z
    Bit.sum (i.offset j k) i j k u =
      2*(m:ℝ)*(frac r a u + frac r b u + frac r c u - 2) := by
  have w := single_units hr hm x hu
  have v := single_units hr hm y hu
  have t := single_units hr hm z hu
  simp only [Bit.sum,Bit.offset]
  push_cast
  unfold centered at w v t
  linarith

theorem inner :
    let i := bit hr hm x
    let j := bit hr hm y
    let k := bit hr hm z
    2*(m:ℝ)*error m r a b c = Bit.hinge (i.offset j k) i j k -
      max (Bit.average (i.offset j k) i j k) 0 := by
  have l : (0:ℝ) ≤ 2*m := by positivity
  dsimp only
  rw [error,response,mul_sub,← integral_const_mul,Bit.hinge,clipped,mul_max_of_nonneg _ _ l,
    mul_zero,shift_eq hr m x y z,average_eq hr hm x y z]
  congr 1
  apply integral_congr_ae
  filter_upwards [good m] with u hu
  change 2*(m:ℝ)*max (frac r a u + frac r b u + frac r c u - 2) 0 = _
  rw [mul_max_of_nonneg _ _ l,mul_zero,sample_sum hr hm x y z hu]

theorem conditional (hr : 0 < r) (hm : 0 < m) (d : 3 ∣ m) (a b c : ℝ) :
    0 ≤ error m r a b c ∧ 2*(m:ℝ)*error m r a b c ≤ tent (shift m (-(a+b+c)) r) := by
  have done (e : error m r a b c = 0) :
      0 ≤ error m r a b c ∧ 2*(m:ℝ)*error m r a b c ≤ tent (shift m (-(a+b+c)) r) :=
    by rw [e,mul_zero]; exact ⟨le_rfl,tent_nn _⟩
  by_cases x : |a| < r
  · by_cases y : |b| < r
    · by_cases z : |c| < r
      · rw [← mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 2*m),inner hr hm x y z,
          ← average_eq hr hm x y z]
        exact ⟨sub_nonneg.mpr (Bit.positive _ _ _ _), Bit.envelope _ _ _ d⟩
      · exact done ((cycle _ _ _ _ _).trans (outside hr hm (le_of_not_gt z) _ _))
    · exact done ((swap _ _ _ _ _).trans (outside hr hm (le_of_not_gt y) _ _))
  · exact done (outside hr hm (le_of_not_gt x) _ _)

end FlagResolution.Phase
