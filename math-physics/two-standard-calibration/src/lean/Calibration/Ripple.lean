module
public import Calibration.Gap
@[expose] public section
noncomputable section
namespace Calibration
open Real

def ripple (q : ℕ) (s t : ℝ) := t + s/(2*π) * sin (t*q*(2*π))

theorem ripple_shift (q : ℕ) {s : ℝ} (hs : 0 ≤ s) (x h : ℝ) (p : ℤ) :
    |defect (ripple q s) (x+h) - defect (ripple q s) x| ≤ s * |q*h-p| := by
  have hπ := pi_pos
  have he (y : ℝ) : defect (ripple q s) y = s/(2*π)*sin (y*q*(2*π)) := by
    simp [defect,ripple]
  rw [he,he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s/(2*π))]
  have hm := abs_sin_sub_sin_le ((x+h)*q*(2*π)) (x*q*(2*π) + p*(2*π))
  rw [sin_add_int_mul_two_pi,show (x+h)*q*(2*π)-(x*q*(2*π)+p*(2*π)) =
    (q*h-p)*(2*π) by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hm
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ s/(2*π))).trans
  exact le_of_eq (by field_simp)

theorem ripple_mono (q : ℕ) {s : ℝ} (hs : 0 ≤ s) (hc : q*s ≤ 1) :
    Monotone (ripple q s) := by
  intro x y h
  have hd := ripple_shift q hs x (y-x) 0
  rw [real_query,add_sub_cancel,Int.cast_zero,sub_zero,abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))] at hd
  linarith [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]

theorem all_starts {a e s : ℝ} {q : ℕ} {p : ℤ} (hs : 0 ≤ s)
    (h : s*|q*a-p| ≤ e) (u : ℝ × ℝ) (hu : legal a u) :
    |defect (ripple q s) (u.1+u.2)-defect (ripple q s) u.1| ≤ e := by
  rcases hu.2.2 with h'|h' <;> rw [h']
  · apply (ripple_shift q hs u.1 1 q).trans
    simpa using (mul_nonneg hs (abs_nonneg _)).trans h
  · exact (ripple_shift q hs u.1 a p).trans h

theorem ripple_loss {a e s b : ℝ} {N q : ℕ} {p : ℤ} (hq : 0 < q)
    (hs : 0 ≤ s) (hc : q*s ≤ 1) (h : s*|q*a-p| ≤ e) (hb : cert a N e b) :
    s/(2*π) ≤ b := by
  obtain ⟨A,hA,hb'⟩ := hb
  have ht := hb' (ripple q s) (ripple_mono q hs hc)
    (fun u hu => all_starts hs h u ((hA.2 _).2 u hu))
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by positivity
  have hu := ht (1/(4*q)) ⟨by positivity,by rw [div_le_iff₀ (by positivity)]; linarith⟩
  have hang : 1/(4*(q:ℝ))*q*(2*π) = π/2 := by field_simp; norm_num
  unfold defect ripple at hu
  rw [hang,sin_pi_div_two] at hu
  simpa using (abs_le.mp hu).2

theorem precision_lower {a e b : ℝ} {N : ℕ} (ha : 1 < a)
    (he : 0 ≤ e) (ht : e ≤ 1/2) (hb : cert a N e b) :
    √e/(4*π) ≤ b := by
  have hπ := pi_pos
  rcases he.eq_or_lt with h|h
  · subst e
    simpa using (show (0:ℝ) ≤ b from le_trans (by positivity) (budget_lower ha le_rfl hb))
  have hr := sqrt_pos_of_pos h
  have hr' : √e ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  let M := ⌈1/√e⌉₊
  have hl : 1/√e ≤ (M:ℝ) := Nat.le_ceil _
  have hu : (M:ℝ) < 1/√e + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hl
  obtain ⟨q,hq,hm,hd⟩ := exists_nat_abs_mul_sub_round_le a (n := M) (by exact_mod_cast hM)
  have hq' : (q:ℝ) ≤ M := by exact_mod_cast hm
  have hu' : (M:ℝ)-1 < 1/√e := by linarith
  have hc : (q:ℝ)*(√e/2) ≤ 1 := by
    linarith [(lt_div_iff₀ hr).mp hu',mul_le_mul_of_nonneg_right hq' hr.le]
  have hh : 1/((M:ℝ)+1) ≤ √e := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hr).mp hl]
  have hy : √e/2 * |q*a - round (q*a)| ≤ e := by
    nlinarith [mul_le_mul_of_nonneg_left (hd.trans hh) hr.le,sq_sqrt he]
  convert ripple_loss hq (by positivity) hc hy hb using 1
  ring

theorem forces_bad {a : ℝ} (h : uniform a) : bad a := by
  obtain ⟨K,hk,hc⟩ := h
  have hp := pi_pos
  let r := 1/(4*π*K)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min 1 (r^2),by positivity,fun q hq p => ?_⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by positivity
  let d := |q*a-p|
  have hd : 0 ≤ d := abs_nonneg _
  by_cases hb : d ≤ q
  · let e := 1/(2*(q:ℝ))*d
    have he : 0 ≤ e := by unfold e; positivity
    have ht : e ≤ 1/2 := by
      unfold e
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hl : 1/(2*(q:ℝ))/(2*π) ≤ K*√e := by
      by_contra! hsmall
      obtain ⟨N,hN⟩ := exists_nat_gt (K/(1/(2*(q:ℝ))/(2*π) - K*√e))
      have hN' : (0:ℝ) < N := lt_trans (div_pos hk (sub_pos.mpr hsmall)) hN
      have hh := ripple_loss (p := p) hq (by positivity : 0 ≤ 1/(2*(q:ℝ)))
        (by field_simp; linarith) (le_refl e) (hc N (by exact_mod_cast hN') e he ht)
      have hz := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hN
      have hw : K*(1/(N:ℝ)) < 1/(2*(q:ℝ))/(2*π) - K*√e := by
        rw [← mul_div_assoc,div_lt_iff₀ hN']; linarith
      linarith
    have hl' : r ≤ q*√e := by
      unfold r
      field_simp at hl ⊢
      linarith
    apply (min_le_right _ _).trans
    have hsq := pow_le_pow_left₀ hr.le hl' 2
    rw [mul_pow,sq_sqrt he] at hsq
    apply hsq.trans
    change (q:ℝ)^2 * (1/(2*(q:ℝ))*d) ≤ q*d
    field_simp
    nlinarith
  · apply (min_le_left _ _).trans
    change 1 ≤ (q:ℝ)*d
    nlinarith

end Calibration
