module

public import Survival.Blocks

@[expose] public section
noncomputable section
namespace Survival

open Finset

/-- Convex combination with long fraction t, in units of one leaf. -/
def mix (t a b : ℝ) : ℝ := (1-t)*a+t*b

theorem complementary_fractions (t a b : ℝ) :
    mix t a b + mix (1-t) a b = a+b := by unfold mix; ring

theorem swapped_history (h d k : ℕ) (t : ℝ) :
    mix t (present (h+d) k) (present (2*h) k) +
      mix (1-t) (present (h+d) k) (present (2*h) k) =
          (present (h+d) k : ℝ)+present (2*h) k ∧
    mix t (present d k) (present h k) + mix (1-t) (present d k) (present h k) =
          (present d k : ℝ)+present h k := by
  exact ⟨complementary_fractions _ _ _,complementary_fractions _ _ _⟩

theorem preceding_image (h t k : ℕ) :
    present (h+t) k - present t k = shiftedLength h t k := rfl

def oldProfile (t : ℝ) (h d k : ℕ) : ℝ :=
  mix t (layerHit h d k) (layerHit h h k)

theorem profile_increment (t : ℝ) (h d k : ℕ) :
    mix t (shiftedLength h d (k+1)) (shiftedLength h h (k+1)) -
    mix t (shiftedLength h d k) (shiftedLength h h k) =
    oldProfile t h d (k+1) := by
  rw [light_step,light_step]
  simp only [Nat.cast_add,oldProfile,mix]
  ring

theorem fixed_old_total (t : ℝ) (h d n : ℕ) (a : h+d ≤ n) (b : 2*h ≤ n) :
    mix t (shiftedLength h d n) (shiftedLength h h n) = h := by
  rw [plateau (by omega : d+h ≤ n), plateau (by omega : h+h ≤ n)]
  unfold mix
  ring

theorem before_first (t : ℝ) {h d k : ℕ} (hk : k ≤ d) (hd : d ≤ h) :
    oldProfile t h d k = 0 := by
  have l : ¬ (d < k ∧ k ≤ d+h) := by omega
  have u : ¬ (h < k ∧ k ≤ h+h) := by omega
  simp [oldProfile,layerHit,l,u,mix]

theorem after_first (t : ℝ) {h d : ℕ} (hd : d < h) :
    oldProfile t h d (d+1) = 1-t := by
  have a : d < d+1 ∧ d+1 ≤ d+h := by omega
  have b : ¬ (h < d+1 ∧ d+1 ≤ h+h) := by omega
  simp only [oldProfile,layerHit,ite_eq_left a,ite_eq_right b]
  simp [mix]

/-- The two non-overlapping tails of the shifted unit windows. -/
theorem outside_overlap {d h : ℕ} (hd : d ≤ h) (k : ℕ) :
    |oldProfile 0 h d k - oldProfile 1 h d k| =
    (layerHit (h-d) d k : ℝ) + layerHit (h-d) (h+d) k := by
  simp only [oldProfile,mix,layerHit]
  split_ifs <;> first | omega | norm_num

theorem relocation_distance {d h : ℕ} (hd : d ≤ h) :
    ∑ k ∈ range (2*h), |oldProfile 0 h d (k+1) - oldProfile 1 h d (k+1)| =
    2*((h:ℝ)-d) := by
  simp_rw [outside_overlap hd]
  rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,sum_lights,sum_lights,
     plateau (by omega : d+(h-d) ≤ 2*h),plateau (by omega : h+d+(h-d) ≤ 2*h),
     Nat.cast_sub hd]
  ring

theorem disappearance (t : ℝ) {h d n : ℕ} (hd : d ≤ h) (hn : h ≤ n) :
    mix t 0 (remaining h d n) = t*((h:ℝ)-d) := by
  rw [remaining_total _ hn,Nat.cast_sub hd]
  unfold mix
  ring

theorem quarter_example {a : ℝ} (h : 0 ≤ a) :
    |a-0|/2 = (2*a)/4 := by rw [sub_zero,abs_of_nonneg h]; ring


end Survival
