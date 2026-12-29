module

public import FlagResolution.Envelope
public import FlagResolution.Mix

/-! # Single-cut reconstruction by reflected scores -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set Scores

variable {m : ℕ} {r a : ℝ}

def frac (r : ℝ) (a : ℝ) (u : Space m) := (train r u).frac a
def value (r : ℝ) (i : Query) (u : Space m) := clipped (train r u).frac i
def response (m : ℕ) (r : ℝ) (i : Query) := ∫ u, value r i u ∂law m

theorem meas_frac {X : Type*} [MeasurableSpace X] {R : X → ℝ} {U : X → Space m}
    (v : Measurable R) (w : Measurable U) (a : ℝ) :
    Measurable (fun x => frac (R x) a (U x)) := by
  have b {s : X → ℝ} (h : Measurable s) : Measurable (fun x => below (s x) a) :=
    Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const
  have z (i : Fin m) : Measurable (fun x => score (R x) (U x) i) := by
    unfold score
    exact (v.mul (measurable_const.add ((measurable_pi_apply i).comp w))).div_const _
  have f : Measurable (fun x => (train (R x) (U x)).lost a) := by
    simp only [train,paired]
    exact Finset.measurable_sum _ fun j _ => (b (z j)).add (b (z j).neg)
  exact measurable_const.sub ((measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp f
    |>.div_const _)

theorem meas_value {X : Type*} [MeasurableSpace X] {R : X → ℝ} {U : X → Space m}
    (v : Measurable R) (w : Measurable U) (i : Query) :
    Measurable (fun x => value (R x) i (U x)) := by
  have t := meas_frac v w
  cases i with
  | A a | B a | C a => exact t a
  | CA x y | CB x y | AB x y =>
    exact (((t x).add (t y)).sub measurable_const).max measurable_const
  | T x y z => exact ((((t x).add (t y)).add (t z)).sub measurable_const).max measurable_const

theorem value_unit (hm : 0 < m) (r : ℝ) (i : Query) (u : Space m) : value r i u ∈ Icc (0:ℝ) 1 := by
  have v := (Poly.draw ℚ (by omega : 0 < 2*m) (train r u)).bounded i
  rw [Poly.read] at v
  exact v

theorem value_int (hm : 0 < m) (r : ℝ) (i : Query) :
    Integrable (value r i) (law m) :=
  unit_int (meas_value measurable_const measurable_id i).aemeasurable (value_unit hm r i)

theorem frac_unit (hm : 0 < m) (r a : ℝ) (u : Space m) : frac r a u ∈ Icc (0:ℝ) 1 :=
  value_unit hm r (.A a) u

theorem frac_int (hm : 0 < m) (r a : ℝ) : Integrable (frac r a) (law m) :=
  value_int hm r (.A a)

def bit (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) : Bit m where
  j := bucket hr hm ha
  a := a
  x := part m r a
  part_ok := by
    have u := Nat.floor_le (distance_bounds hr hm ha).1
    have l := Nat.lt_floor_add_one (distance m r a)
    unfold part cell
    exact ⟨sub_nonneg.mpr u, by linarith⟩

def centered (b : Bit m) (u : Space m) := (base b.a b.j : ℝ) + b.val u

theorem single_units (hr : 0 < r) (hm : 0 < m) (ha : |a| < r)
    {u : Space m} (hu : valid u) :
    2*(m:ℝ) * frac r a u = m + centered (bit hr hm ha) u := by
  rw [centered,Bit.val_eq,← add_assoc]
  exact frac_units hr hm ha hu

theorem ramp_units (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) :
    2*(m:ℝ) * ramp r a = m + (base a (cell m r a):ℝ) + chance a (part m r a) := by
  rw [add_assoc,base_balance,ramp_mid hr (abs_lt.mp ha).1.le (abs_lt.mp ha).2.le,line]
  field_simp
  ring

theorem frac_mean (hr : 0 < r) (hm : 0 < m) (a : ℝ) :
    (∫ u, frac r a u ∂law m) = ramp r a := by
  by_cases x : r ≤ a
  · rw [ramp_zero hr x]
    apply integral_eq_zero_of_ae
    filter_upwards [good m] with u hu
    exact upper hr hu hm x
  by_cases y : a ≤ -r
  · rw [ramp_one hr y]
    calc
      _ = ∫ _u, (1:ℝ) ∂law m := integral_congr_ae ((good m).mono fun _ hu => lower hr hu y)
      _ = 1 := by simp
  have ha := abs_lt.mpr ⟨lt_of_not_ge y,lt_of_not_ge x⟩
  let b := bit hr hm ha
  apply mul_left_cancel₀ (by positivity : 2*(m:ℝ) ≠ 0)
  rw [← integral_const_mul,ramp_units hr hm ha]
  calc
    _ = ∫ u, ((m:ℝ)+(base a (cell m r a):ℝ)) + b.val u ∂law m := by
        apply integral_congr_ae
        filter_upwards [good m] with u hu
        rw [single_units hr hm ha hu,centered,← add_assoc]
        rfl
    _ = _ := by rw [integral_add (integrable_const _) b.int,integral_const,probReal_univ,
      one_smul,b.integral]; rfl

end FlagResolution.Phase
