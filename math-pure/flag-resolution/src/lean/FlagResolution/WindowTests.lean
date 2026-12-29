module

public import FlagResolution.WindowMeans

/-! # The necessary inequalities for the two dimension tails -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory Report

def floor6 (h : ℝ) := max 0 (max (m₁ h+m₂ h-m₀ h) (2*m₂ h-m₁ h))

def feasible (h a b : ℝ) :=
  6*floor6 h ≤ b ∧ 4*m₁ h+2*m₂ h ≤ a ∧ 4*(m₁ h+m₂ h) ≤ a+b/3 ∧ b ≤ a ∧ a ≤ 1

def frontier4 (h v : ℝ) := 4*(m₁ h+m₂ h)-2*v

variable {h : ℝ} {P : Law} (hp : 0 < h) (e : fit h P)

theorem order (hp : 0 < h) :
    0 < m₂ h ∧ m₂ h < m₁ h ∧ m₁ h < m₀ h := by
  have l := diff_strict (show 0 ≤ h from hp.le) (by linarith : h < 2*h) hp
  have r := diff_strict (le_refl 0) hp hp
  rw [show h+h=2*h by ring,show 2*h+h=3*h by ring] at l
  rw [zero_add,gaussian_half,show h+h=2*h by ring] at r
  exact ⟨sub_pos.mpr (gaussian_strict (by linarith)),l,r⟩

theorem gap_pos (hp : 0 < h) : floor6 h < m₂ h := by
  obtain ⟨a,b,c⟩ := order hp
  exact max_lt a (max_lt (by linarith) (by linarith))

theorem tail_bounds (hp : 0 < h) (e : fit h P) :
    Bounds (m₀ h) (m₁ h) (m₂ h) (P.tail 4) (P.tail 6) := by
  have x := x_mean e
  have y := y_mean hp e
  have z := z_mean hp e
  have a := event_report P 4
  have b := event_report P 6
  have t := (balance e).mono fun _ v => bounds v hp
  exact ⟨((y.mul 4).add (z.mul 2)).ae_le a (t.mono fun _ w => w.low),
    ((y.add z).mul 4).ae_le (a.add (b.mul (1/3))) (t.mono fun _ w => w.mix),
    (((y.add z).sub x).mul 6).ae_le b (t.mono fun _ w => w.gap),
    (((z.mul 2).sub y).mul 6).ae_le b (t.mono fun _ w => w.endgap)⟩

theorem necessary (hp : 0 < h) (e : fit h P) : feasible h (P.tail 4) (P.tail 6) := by
  obtain ⟨a,b,c,d⟩ := tail_bounds hp e
  have k := event_report P 4
  have t := event_report P 6
  refine ⟨?_,a,by linarith,?_,?_⟩
  · have u := (const P 0).mono t fun w => by unfold event; split <;> norm_num
    unfold floor6
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6),mul_zero]
    exact max_le u (max_le c d)
  · exact t.mono k fun w => by unfold event; split_ifs <;> first | norm_num; done | omega
  exact k.mono (const P 1) fun w => by unfold event; split <;> norm_num

end FlagResolution.Window
