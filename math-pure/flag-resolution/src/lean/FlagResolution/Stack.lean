module

public import FlagResolution.LossBound
public import FlagResolution.Clearance

/-! # Summing a string of adjacent resolutions without double counting -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Finset

def cover (u : ℕ) : ℕ → ℝ → ℝ
  | 0, t => tent (t-resolution u)
  | n+1, t => cover u n t + tent (t-resolution (u+(n+1))) - overlap (t-resolution (u+n))

theorem step (u n : ℕ) (t : ℝ) :
    t - (resolution (u+(n+1)):ℝ) = t - resolution (u+n) - 3 := by
  simp only [resolution]
  push_cast
  ring

theorem retains (u n : ℕ) (t : ℝ) :
    tent (t-resolution (u+n)) ≤ cover u n t ∧ cover u n t ≤ cover u (n+1) t := by
  have next (i : ℕ) : cover u i t ≤ cover u (i+1) t := by
    rw [cover,step]
    linarith [(overlap_le (t-resolution (u+i))).2]
  refine ⟨?_,next n⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cover]
    linarith [(overlap_le (t-resolution (u+n))).1]

theorem cover_int (u n : ℕ) : Integrable (cover u n) := by
  induction n with
  | zero => exact quadratic_int.comp_sub_right _
  | succ n ih => exact (ih.add (quadratic_int.comp_sub_right _)).sub (overlap_int.comp_sub_right _)

def areaSum (n : ℕ) : ℝ := (n+1:ℝ)*(2/3) - (n:ℝ)/96

theorem cover_area (u n : ℕ) : (∫ t, cover u n t) = areaSum n := by
  induction n with
  | zero =>
    simp only [cover,integral_sub_right_eq_self,quadratic_area]
    norm_num [areaSum]
  | succ n ih =>
    simp only [cover]
    have p : Integrable (fun t : ℝ => tent (t - resolution (u+(n+1)))) :=
      quadratic_int.comp_sub_right _
    have w : Integrable (fun t : ℝ => overlap (t - resolution (u+n))) :=
      overlap_int.comp_sub_right _
    have a : Integrable (fun t : ℝ => cover u n t + tent (t - resolution (u+(n+1)))) :=
      (cover_int u n).add p
    rw [integral_sub a w,integral_add (cover_int u n) p,ih,integral_sub_right_eq_self,quadratic_area,
      integral_sub_right_eq_self,overlap_area]
    unfold areaSum
    push_cast
    ring

theorem pointwise (u n : ℕ) {s a b c : ℝ} (hs : 0 < s) (e : s = -(a+b+c)) (t : ℝ) :
    ∑ i ∈ range (n+1), loss (resolution (u+i)) s a b c t ≤
      prefactor (resolution u)*cover u n t := by
  have j : 3 ≤ resolution u := by unfold resolution; omega
  have l (i : ℕ) := (common_bound j
    (show resolution u ≤ resolution (u+i) by unfold resolution; omega) (dvd_mul_right 3 _)
      hs e t).2
  induction n with
  | zero => simpa only [Nat.zero_add,sum_range_one,cover,Nat.add_zero] using l 0
  | succ n ih =>
    rw [sum_range_succ]
    by_cases w : loss (resolution (u+(n+1))) s a b c t = 0
    · rw [w,add_zero]
      exact ih.trans (mul_le_mul_of_nonneg_left (retains u n t).2 (pre_pos j).le)
    · have z (i : ℕ) (hi : i ∈ range (n+1)) : loss (resolution (u+i)) s a b c t = 0 := by
        rw [mem_range] at hi
        exact exclusive (resolution_pos _) (by unfold resolution; omega) hs w
      rw [sum_eq_zero z,zero_add]
      exact (l _).trans (mul_le_mul_of_nonneg_left (retains u _ t).1 (pre_pos j).le)

end FlagResolution.Phase
