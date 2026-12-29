module

public import FlagResolution.CellSample

/-! # Bounds at zero and in the Gaussian tail -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Set Filter Topology Real

theorem cum_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cum a := cum_zero ▸ cum_mono ha

theorem cum_pos {a : ℝ} (ha : 0 < a) : 0 < cum a :=
  cum_zero ▸ cum_strict le_rfl ha

theorem left_endpoint {b : ℝ} (hb : 0 < b) (h : b ≤ 1) : cum b ≤ 2*b*g b := by
  have t : ∀ x ∈ Icc (0:ℝ) b, g x ≤ 2*g b := by
    rintro x ⟨l,r⟩
    have v : c₀ ≤ 2*φ b := by
      unfold φ
      have u : (1:ℝ)/2 ≤ exp (-(1/2:ℝ)*b^2) :=
        le_trans (by nlinarith) (add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left u c_pos.le]
    have k : φ x ≤ c₀ := by
      have u : exp (-(1/2:ℝ)*x^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left u c_pos.le).trans (by rw [mul_one])
    have bnd : curvature x ≤ 4*curvature b := by
      unfold curvature
      nlinarith [mul_le_mul_of_nonneg_right r (phi_pos x).le,
        mul_le_mul_of_nonneg_left (k.trans v) hb.le,mul_pos hb (phi_pos b)]
    nlinarith [g_sq l,g_sq hb.le,g_nn x,g_nn b]
  have k := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb.le (g_cont.intervalIntegrable 0 b)
    (intervalIntegrable_const (c := 2*g b)) t
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at k
  unfold cum
  linarith

theorem tail_endpoint {b : ℝ} (hb : 0 < b) : b*remainder b ≤ 2*g b := by
  let F := fun x => cum x + 2*g x/x
  have d (x : ℝ) (p : 0 < x) : HasDerivAt F (-(g x / x^2)) x := by
    have u := (cum_deriv x).add (((g_deriv p).const_mul 2).div (hasDerivAt_id' x) p.ne')
    convert u using 1
    have z := g_pos p
    have k := g_sq p.le
    unfold curvature at k
    field_simp
    linear_combination (1-x^2) * k
  have mono : AntitoneOn F (Ici b) := by
    have v (x) (l : x ∈ Ici b) := d x (hb.trans_le l)
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (v x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (v x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(v x (interior_subset hx)).deriv]
      exact neg_nonpos.mpr (div_nonneg (g_nn _) (sq_nonneg _))
  have u : I ≤ F b := by
    apply le_of_tendsto_of_tendsto cum_limit tendsto_const_nhds
    filter_upwards [eventually_ge_atTop b] with x hx
    apply le_trans _ (mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (g_nn x))
      (hb.trans_le hx).le)
  unfold F at u
  rw [mul_comm,remainder,← le_div_iff₀ hb]
  linarith

theorem endpoint_ratios {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    (b-a)/b ≤ 3*(mass a b/cum b)+b*(b-a) ∧
    b*(b-a)*remainder b ≤ 3*mass a b := by
  have y := ha.trans_lt h
  have z := right_mass ha h.le
  have c := cum_pos y
  have d := mass_pos ha h
  constructor
  · by_cases x : b ≤ 1
    · have p := mul_le_mul_of_nonneg_left (left_endpoint y x) (sub_pos.mpr h).le
      have k : (b-a)/b ≤ 3*(mass a b/cum b) := by
        rw [← mul_div_assoc,div_le_div_iff₀ y c]
        linarith [mul_le_mul_of_nonneg_right z y.le]
      exact k.trans (le_add_of_nonneg_right (mul_nonneg y.le (sub_pos.mpr h).le))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [div_le_iff₀ y]
      nlinarith [mul_nonneg (sub_pos.mpr h).le
        (show 0 ≤ b^2 - 1 by nlinarith)]
  · linarith [mul_le_mul_of_nonneg_left (tail_endpoint y) (sub_pos.mpr h).le]

end FlagResolution
