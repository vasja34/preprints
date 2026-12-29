module

public import FlagResolution.Reports

/-! # Conditional ranks for a uniform score on a symmetric interval -/

@[expose] public section
noncomputable section
namespace FlagResolution

def line (r a : ℝ) := (r-a)/(2*r)
def ramp (r a : ℝ) := max (min (line r a) 1) 0

theorem ramp_bounds (r a : ℝ) : ramp r a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

variable {r : ℝ} (hr : 0 < r)

include hr

theorem ramp_symm (a : ℝ) : ramp r (-a) = 1 - ramp r a := by
  have e : line r (-a) = 1 - line r a := by unfold line; field_simp; ring
  unfold ramp
  rw [e]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem ramp_half : ramp r 0 = 1/2 := by
  have := ramp_symm hr 0
  rw [neg_zero] at this
  linarith

theorem ramp_anti : Antitone (ramp r) :=
  fun _ _ h => max_le_max (min_le_min
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (by positivity : 0 ≤ 2*r)) le_rfl) le_rfl

theorem ramp_zero {a : ℝ} (h : r ≤ a) : ramp r a = 0 := by
  exact max_eq_right (le_trans (min_le_left _ _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)))

theorem ramp_one {a : ℝ} (h : a ≤ -r) : ramp r a = 1 := by
  have := ramp_symm hr a
  rw [ramp_zero hr (by linarith : r ≤ -a)] at this
  linarith

theorem ramp_mid {a : ℝ} (l : -r ≤ a) (u : a ≤ r) : ramp r a = line r a := by
  have e : line r a ≤ 1 := (div_le_one (by positivity : 0 < 2*r)).mpr (by linarith)
  have z : 0 ≤ line r a := div_nonneg (sub_nonneg.mpr u) (by positivity)
  rw [ramp,min_eq_left e,max_eq_left z]

theorem high_pair {a b : ℝ} (h : a+b ≤ 0) : 1 ≤ ramp r a + ramp r b := by
  have e := ramp_anti hr (by linarith : a ≤ -b)
  rw [ramp_symm hr] at e
  linarith

theorem low_pair {a b : ℝ} (h : 0 ≤ a+b) : ramp r a + ramp r b ≤ 1 := by
  have e := ramp_anti hr (by linarith : -b ≤ a)
  rw [ramp_symm hr] at e
  linarith

theorem ramp_pair (a b : ℝ) : max (ramp r a + ramp r b - 1) 0 = pair (ramp r) a b := by
  unfold pair
  split
  · rename_i h
    exact max_eq_left (sub_nonneg.mpr (high_pair hr h.le))
  · rename_i h
    exact max_eq_right (sub_nonpos.mpr (low_pair hr (le_of_not_gt h)))

theorem ramp_middle {c a b : ℝ} (e : inside c a b) (h : -(c+a+b) ≤ r) :
    ramp r c + ramp r a + ramp r b - 2 = -ramp r (-(c+a+b)) := by
  obtain ⟨x,y,z⟩ := e
  rw [ramp_mid hr (by linarith : -r ≤ c) (by linarith),
    ramp_mid hr (by linarith : -r ≤ a) (by linarith),
    ramp_mid hr (by linarith : -r ≤ b) (by linarith),
    ramp_mid hr (by linarith : -r ≤ -(c+a+b)) h]
  unfold line
  field_simp
  ring

theorem ramp_outer {c a b : ℝ} (e : inside c a b) (h : r ≤ -(c+a+b)) :
    2 ≤ ramp r c + ramp r a + ramp r b := by
  obtain ⟨x,y,z⟩ := e
  by_cases u : c ≤ -r
  · rw [ramp_one hr u]
    linarith [high_pair hr z.le]
  by_cases v : a ≤ -r
  · rw [ramp_one hr v]
    linarith [high_pair hr y.le]
  by_cases w : b ≤ -r
  · rw [ramp_one hr w]
    linarith [high_pair hr x.le]
  rw [ramp_mid hr (le_of_not_ge u) (by linarith), ramp_mid hr (le_of_not_ge v) (by linarith),
    ramp_mid hr (le_of_not_ge w) (by linarith)]
  unfold line
  rw [← add_div,← add_div,le_div_iff₀ (by positivity : 0 < 2*r)]
  linarith

theorem ramp_triple (c a b : ℝ) :
    max (ramp r c + ramp r a + ramp r b - 2) 0 = flat (ramp r) (.T c a b) := by
  rw [flat]
  split
  · rename_i h
    rcases le_total (-(c+a+b)) r with e | e
    · rw [ramp_middle hr h e,neg_add_cancel,max_eq_right
        (neg_nonpos.mpr (ramp_bounds _ _).1)]
    · rw [ramp_zero hr e,add_zero,max_eq_left (sub_nonneg.mpr (ramp_outer hr h e))]
  · rename_i h
    apply max_eq_right
    unfold inside at h
    by_cases x : c+a < 0
    · by_cases y : c+b < 0
      · have z : 0 ≤ a+b := le_of_not_gt fun t => h ⟨x,y,t⟩
        linarith [low_pair hr z,(ramp_bounds r c).2]
      · linarith [low_pair hr (le_of_not_gt y),(ramp_bounds r a).2]
    · linarith [low_pair hr (le_of_not_gt x),(ramp_bounds r b).2]

theorem ramp_table (i : Query) : clipped (ramp r) i = flat (ramp r) i := by
  cases i with
  | A | B | C => rfl
  | T c a b => exact ramp_triple hr c a b
  | AB a b | CA a b | CB a b => exact ramp_pair hr a b

end FlagResolution
