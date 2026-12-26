module
public import Calibration.Returns
@[expose] public section
noncomputable section
namespace Calibration
open Real

def wave (b t : ℝ) := b/(4*π) * cos ((t-1/2)*(2*π)/b)

def glued (b t : ℝ) := t + if t ≤ 1 then wave b t else wave b (t-1)

theorem wave_order {b : ℝ} (hb : 0 < b) : Monotone (fun t => t + wave b t) := by
  intro x y h
  have hp := pi_pos
  have hs := abs_cos_sub_cos_le ((x-1/2)*(2*π)/b) ((y-1/2)*(2*π)/b)
  have hh : |wave b x - wave b y| ≤ (y-x)/2 := by
    unfold wave
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ b/(4*π))]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b/(4*π))).trans
    rw [← sub_div,← sub_mul,sub_sub_sub_cancel_right,abs_div,abs_mul,abs_of_pos hb,
      abs_of_pos (by positivity : 0 < 2*π), abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by field_simp; ring)
  dsimp
  linarith [(abs_le.mp hh).2]

theorem join (b : ℝ) : wave b 0 = wave b 1 := by
  unfold wave
  rw [show (0-1/2)*(2*π)/b = -((1-1/2)*(2*π)/b) by ring,cos_neg]

theorem glued_mono {b : ℝ} (hb : 0 < b) : Monotone (glued b) := by
  intro x y h
  have hm := wave_order hb
  unfold glued
  split_ifs with hx hy hy
  · exact hm h
  · have he := hm hx
    have hf := hm (show 0 ≤ y-1 by linarith)
    dsimp at he hf
    linarith [join b]
  · linarith
  · have hf := hm (show x-1 ≤ y-1 by linarith)
    dsimp at hf
    linarith

theorem glued_pass {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    glued b (x+1) - glued b x = 1 ∧ glued b (x+(1+b)) - glued b x = 1+b := by
  obtain ⟨hx,hy⟩ := hx
  have h : wave b (x+b) = wave b x := by
    unfold wave
    rw [show (x+b-1/2)*(2*π)/b = (x-1/2)*(2*π)/b + 2*π by field_simp; ring,cos_add_two_pi]
  unfold glued
  simp only [ite_true,hy,ite_eq_right (by linarith : ¬x+(1+b) ≤ 1),
    show x+(1+b)-1=x+b by ring,h,add_sub_cancel_right]
  split_ifs with h'
  · have : x = 0 := by linarith
    subst x
    simp only [zero_add]
    constructor <;> linarith [join b]
  · constructor <;> ring

theorem glued_fails {b : ℝ} (hb : 0 < b) (ht : b ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, defect (glued b) t ≠ 0 := by
  by_contra! h
  have u := h (1/2) ⟨by norm_num,by norm_num⟩
  have v := h (1/2+b/2) ⟨by linarith,by linarith⟩
  have he : (1/2+b/2-1/2)*(2*π)/b = π := by field_simp; ring
  unfold defect glued wave at u v
  rw [ite_eq_left (by linarith : 1/2+b/2 ≤ 1),he,cos_pi] at v
  rw [ite_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),sub_self,zero_mul,zero_div,cos_zero] at u
  linarith [show 0 < b/(4*π) by positivity]

theorem exact_window {C : ℝ → ℝ} (hc : Monotone C)
    (h : ∀ u, legal (√2) u → C (u.1+u.2)-C u.1 = u.2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : defect C t = 0 := by
  by_contra hh
  have hp := abs_pos.mpr hh
  obtain ⟨N,hN⟩ := exists_nat_gt (18/|defect C t|)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨A,hA,hb⟩ := sharp_upper (by exact_mod_cast hn : 0 < N) le_rfl (by norm_num)
  have hf : passes C 0 (A C) := by
    intro u hu
    rw [real_query,h u ((hA.2 C).2 u hu),sub_self,abs_zero]
  have hg := hb C hc hf t ht
  rw [sqrt_zero,mul_zero,add_zero,le_div_iff₀ (by positivity)] at hg
  linarith [(div_lt_iff₀ hp).mp hN]

end Calibration
