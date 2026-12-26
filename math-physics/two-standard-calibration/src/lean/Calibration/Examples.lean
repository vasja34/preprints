module
public import Calibration.Window
@[expose] public section
noncomputable section
namespace Calibration
open Real

theorem hand_pair : pell 2 = (7,5) := by norm_num [pell]

theorem eleventh_pair : pell 10 = (8119,5741) := by norm_num [pell]

theorem hand_order : 0 < 3*√2-4 ∧ 3*√2-4 < √2-1 ∧ √2-1 < 4*√2-5 ∧
    4*√2-5 < 2*√2-2 ∧ 2*√2-2 < 1 := by
  have := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := sqrt_nonneg 2
  have hl : 7/5 < √2 := by nlinarith
  have hu : √2 < 3/2 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem hand_bound : cert (√2) 13 (1/100) (55/100) := by
  have h := pell_approx 2
  rw [hand_pair] at h
  convert schedule_bound (K := 2) (q := 5) (p := 7) (N := 13) ratio.1 (by simp)
    (by norm_num : (0:ℝ) ≤ 1/100) (by decide) h.1 (by norm_num : (1:ℝ)/2 ≤ 1) h.2
    (by decide) using 1
  norm_num

theorem changed_cutoff : (2:ℝ)^2*(1/16) ≤ 1 ∧ 1 < (5:ℝ)^2*(1/16) := by norm_num

theorem reference_bounds : 3*(5:ℝ)*(1/50)+2/5 = 7/10 ∧
    3*(2:ℝ)*(1/16)+2/2 = 11/8 := by norm_num

theorem rational_obstruction {a : ℝ} {q : ℕ} {p : ℤ} (hq : 0 < q) (ha : q*a = p)
    {N : ℕ} {b : ℝ} (h : cert a N 0 b) : 1/(4*π*q) ≤ b := by
  have hs : (0:ℝ) < q := by positivity
  convert ripple_loss (p := p) hq (by positivity : 0 ≤ 1/(2*(q:ℝ)))
    (by field_simp; linarith) (by simp [ha]) h using 1
  field_simp
  ring

theorem hand_steps :
    steps (√2) 0 = 1 ∧ steps (√2) 1 = 1 ∧ steps (√2) 2 = 2 ∧ steps (√2) 3 = 1 := by
  have := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := sqrt_nonneg 2
  have hl : 7/5 < √2 := by nlinarith
  have hu : √2 < 3/2 := by nlinarith
  have f1 : ⌊√2⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have f2 : ⌊2*√2⌋ = 2 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have f3 : ⌊3*√2⌋ = 4 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  norm_num [steps,node,Int.fract,f1,f2,f3]
  repeat' apply And.intro
  all_goals apply (Nat.floor_eq_iff (by linarith)).mpr ; push_cast; constructor <;> linarith

theorem ten_queries : (walk (√2) 4).length = 10 := by
  obtain ⟨a,b,c,d⟩ := hand_steps
  simp [walk,a,b,c,d,units]

theorem hand_gaps :
    let r := √2
    let g := 3*r-4
    let f := 3-2*r
    let k := 2*r-2
    0 < f ∧ f < g ∧ (r-1)-g = f ∧ (4*r-5)-(r-1) = g ∧ k-(4*r-5) = f ∧ 1-k = f := by
  have := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := sqrt_nonneg 2
  have hl : 7/5 < √2 := by nlinarith
  have hu : √2 < 3/2 := by nlinarith
  dsimp
  repeat' apply And.intro
  all_goals linarith

end Calibration
