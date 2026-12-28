module

public import PathFactorization.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common input height and a common probe level. No inverse tail is required. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.RealValuedLattice

def height (m : ℕ) (ε : ℝ) : ℝ := 32 * (margin m + 2) / ε^2

def threshold (a ε : ℝ) := a * (1-ε^2/8)

structure Calibration (ε x a p : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  ground : 64 ≤ ε^2*a
  high : 64 ≤ x
  left : x ≤ a
  right : a-x ≤ ε^2*a/32
  measured : p = Real.exp (-a^2/2)

variable {ε x a p : ℝ}

theorem cut_calibration {ι L : Type*} [Nonempty ι] [Fintype ι] [CompleteRankLattice L]
    (v : ι → L2Filtration L) (H : Reference v) (hd : 0 < depth v)
    (he : 0 < ε) (hs : ε ≤ 1) {t : ℝ} (ht : height (Fintype.card ι) ε ≤ t) :
    Calibration ε (t/depth v) (level (mass v t)) (mass v t) := by
  let q := margin (Fintype.card ι)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h₁ : 32*(q+2) ≤ ε^2*t := by
    rw [mul_comm (ε^2)]
    exact (div_le_iff₀ (pow_pos he 2)).mp ht
  have h₂ : 0 ≤ t := le_trans (by unfold height margin; positivity) ht
  have h₃ : 64 ≤ t := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hs 2) h₂]
  have h₄ := le_div_self h₂ hd (depth_le_one v H.unit hd)
  obtain ⟨_,hl,hu,hr⟩ := observed v H hd (show 4 ≤ t by linarith)
  have h₅ := mul_le_mul_of_nonneg_left hl (sq_nonneg ε)
  refine ⟨he,hs,?_,h₃.trans h₄,hl,?_,hr⟩
  · linarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg ε)]
  have h₆ : 32 * (q/depth v + 2) ≤ ε^2 * (t/depth v) := by
    field_simp
    linarith [depth_le_one v H.unit hd]
  unfold offset at hu
  unfold q at h₆
  linarith

theorem tail_ratio {b : ℝ} (h : b ≤ -a^2/2 - 7) : Real.exp b ≤ Real.exp (-a^2/2)/8 := by
  have hs : (8:ℝ) ≤ Real.exp (-a^2/2-b) := by linarith [Real.add_one_le_exp (-a^2/2-b)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hs
  linarith

theorem probe_noise (H : Calibration ε x a p) :
    Q (a+1) + Q x * Q (ε*a/3) ≤ p/4 := by
  have hx : 0 ≤ x := by linarith [H.high]
  have ha : 64 ≤ a := H.high.trans H.left
  have ha' := hx.trans H.left
  have he := H.pos
  have hq := normal_upper (show 0 ≤ a+1 by linarith)
  have hr := mul_le_mul (normal_upper hx) (normal_upper (show 0 ≤ ε*a/3 by positivity))
    (show 0 ≤ Q _ from MeasureTheory.measureReal_nonneg) (Real.exp_pos _).le
  rw [← Real.exp_add] at hr
  have hw : 4096 ≤ ε^2*a^2 := by
    nlinarith [mul_le_mul_of_nonneg_right H.ground ha']
  have hy := mul_le_mul_of_nonneg_left H.right ha'
  have hz := hr.trans (tail_ratio (a := a) (by
    nlinarith [sq_nonneg (a-x)]))
  rw [H.measured]
  linarith [hq.trans (tail_ratio (a := a) (by linarith))]

theorem near_probe {r β σ b : ℝ} (H : Calibration ε x a p) (h₀ : 0 ≤ r)
    (hr : r ≤ ε/5) (heq : β = 1-r^2/2) (hs : 0 ≤ σ) (hw : σ ≤ r) :
    b ≤ threshold a ε + 1/4 → Q x - joint β σ x b ≤ p/4 := by
  intro hb
  apply le_trans _ (probe_noise H)
  apply regression_loss
  intro s w hxs _ hww
  have hx : 0 ≤ x := by linarith [H.high]
  have ha := hx.trans H.left
  have he := H.pos
  have hk : 0 ≤ β := by nlinarith [H.small]
  have hr' := pow_le_pow_left₀ h₀ hr 2
  have hm := mul_le_mul_of_nonneg_left hxs hk
  have hv := mul_le_mul_of_nonneg_left hww.le hs
  have hw' := mul_le_mul_of_nonneg_right (hw.trans hr) (show 0 ≤ ε*a/3 by positivity)
  have hp : r^2*x ≤ (ε/5)^2*a := mul_le_mul hr' H.left hx (sq_nonneg _)
  unfold threshold at hb
  rw [heq] at hm ⊢
  linarith [H.right,H.ground]

theorem far_probe {r β σ b : ℝ} (H : Calibration ε x a p) (hr : ε ≤ r)
    (heq : β = 1-r^2/2) (hs : 0 ≤ σ) (hw : σ ≤ r) :
    threshold a ε - 1/4 ≤ b → joint β σ x b ≤ p/4 := by
  intro hb
  apply le_trans _ (probe_noise H)
  apply regression_upper
  intro s w hxs hsa hww
  have he := H.pos
  have hx : 0 ≤ x := by linarith [H.high]
  have ha := hx.trans H.left
  have ht : a*31/32 ≤ s := by
    nlinarith [H.right,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le H.small 2) ha]
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left hww.le hs
  have h₃ := mul_le_mul_of_nonneg_right hw (show 0 ≤ ε*a/3 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (he.le.trans hr)) ha
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hr 2) ha
  unfold threshold at hb
  rw [heq]
  linarith [H.ground]
end PathFactorization
