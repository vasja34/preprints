module

public import Borrowing.Wave

@[expose] public section

/-! A bounded tangent test on unscaled information. -/
noncomputable section
namespace Borrowing
open Real Finset

def rate (b : ℝ) := π / (b*(b+4))
def coefficient (b : ℝ) := b^2 * rate b
def clip (b x : ℝ) := min x (b^2+b)
def phase (b x : ℝ) := rate b * (clip b x - b^2/2)
def test (b x : ℝ) := tan (phase b x)
def secant (b x : ℝ) := 1/cos (phase b x)

variable {b x y : ℝ}

theorem rate_pos (hb : 4 ≤ b) : 0 < rate b := by
  have hp : 0 < b := by linarith
  unfold rate
  positivity

theorem rate_pi (hb : 4 ≤ b) : rate b * (b*(b+4)) = π := by
  have hp : 0 < b := by linarith
  exact div_mul_cancel₀ _ (by positivity)

theorem coefficient_pos (hb : 4 ≤ b) : 0 < coefficient b := by
  have : 0 < b := by linarith
  exact mul_pos (by positivity) (rate_pos hb)

theorem coefficient_bound (hb : 4 ≤ b) : coefficient b ≤ 4 := by
  have hp : 0 < b := by linarith
  unfold coefficient
  linarith only [rate_pi hb,pi_lt_four,mul_pos hp (rate_pos hb)]

theorem coefficient_loss (hb : 4 ≤ b) : (π - coefficient b)*b ≤ 16 := by
  have h : (π-coefficient b)*b = 4*coefficient b := by
    unfold coefficient
    linarith only [congrArg (fun x => b*x) (rate_pi hb)]
  linarith [coefficient_bound hb]

theorem phase_bound (hb : 4 ≤ b) (hx : 0 ≤ x) :
    |phase b x| ≤ π/2 - rate b*b := by
  have hp : 0 < b := by linarith
  have h0 : 0 ≤ clip b x := le_min hx (by positivity)
  have h1 : clip b x ≤ b^2+b := min_le_right _ _
  have hr := rate_pos hb
  apply abs_le.mpr
  unfold phase
  constructor <;> linarith only [rate_pi hb,mul_nonneg hr.le h0,
    mul_le_mul_of_nonneg_left h1 hr.le,mul_pos hr hp]

theorem cos_margin (hb : 4 ≤ b) (hx : 0 ≤ x) :
    1 ≤ b*cos (phase b x) := by
  have hp : 0 < b := by linarith
  have hr := rate_pos hb
  have h0 := phase_bound hb hx
  have hh : rate b*b ≤ π/2 := by linarith [(abs_nonneg _).trans h0]
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show π/2-rate b*b ≤ π by linarith [pi_pos,mul_pos hr hp]) h0
  rw [cos_pi_div_two_sub,cos_abs] at h
  have hsin := (mul_le_sin (mul_pos hr hp).le hh).trans h
  have eq : b*(2/π*(rate b*b)) = 2*b/(b+4) := by
    unfold rate
    have := pi_pos
    field_simp
  apply le_trans _ (mul_le_mul_of_nonneg_left hsin hp.le)
  rw [eq, le_div_iff₀ (by positivity)]
  linarith

theorem cos_phase_pos (hb : 4 ≤ b) (hx : 0 ≤ x) : 0 < cos (phase b x) :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (cos_margin hb hx)) (by linarith)

theorem secant_bounds (hb : 4 ≤ b) (hx : 0 ≤ x) :
    1 ≤ secant b x ∧ secant b x ≤ b := by
  have hc := cos_phase_pos hb hx
  unfold secant
  rw [le_div_iff₀ hc,div_le_iff₀ hc,one_mul]
  exact ⟨cos_le_one _,cos_margin hb hx⟩

theorem secant_pos (hb : 4 ≤ b) (hx : 0 ≤ x) : 0 < secant b x :=
  zero_lt_one.trans_le (secant_bounds hb hx).1

theorem test_bounds (hb : 4 ≤ b) (hx : 0 ≤ x) : |test b x| ≤ secant b x := by
  have hc := cos_phase_pos hb hx
  rw [test,tan_eq_sin_div_cos, abs_div, abs_of_pos hc,secant]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) hc.le

theorem secant_identity (hb : 4 ≤ b) (hx : 0 ≤ x) :
    secant b x ^ 2 = 1 + test b x ^ 2 := by
  have := cos_phase_pos hb hx
  rw [test,tan_eq_sin_div_cos,secant]
  field_simp
  linarith only [sin_sq_add_cos_sq (phase b x)]

theorem phase_sub (b x y : ℝ) :
    phase b y - phase b x = rate b*(clip b y-clip b x) := by unfold phase; ring

theorem phase_lipschitz (hb : 4 ≤ b) (x y : ℝ) :
    |phase b y-phase b x| ≤ rate b*|y-x| := by
  rw [phase_sub, abs_mul,abs_of_pos (rate_pos hb)]
  apply mul_le_mul_of_nonneg_left _ (rate_pos hb).le
  unfold clip
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right _ h)),abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [min_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right _ h)),abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [min_def]
    split_ifs <;> linarith

theorem test_difference (hb : 4 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    test b y - test b x = sin (phase b y-phase b x)*secant b y*secant b x := by
  have hc := cos_phase_pos hb hx
  have hd := cos_phase_pos hb hy
  simp only [test,tan_eq_sin_div_cos,secant,sin_sub]
  field_simp

theorem secant_difference (hb : 4 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    secant b y - secant b x =
    (cos (phase b x)-cos (phase b y))*secant b y*secant b x := by
  have hc := cos_phase_pos hb hx
  have hd := cos_phase_pos hb hy
  unfold secant
  field_simp

theorem difference_bound {u : ℝ} (hb : 4 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : |u| ≤ |phase b y-phase b x|) :
    b*|u*secant b y*secant b x| ≤ 4*|y-x| * secant b x := by
  have hp : 0 < b := by linarith
  have hr := rate_pos hb
  have sx := secant_pos hb hx
  have sy := secant_pos hb hy
  rw [abs_mul,abs_mul,abs_of_pos sx,abs_of_pos sy]
  have ha := mul_le_mul (hu.trans (phase_lipschitz hb x y)) (secant_bounds hb hy).2
    sy.le (by positivity)
  have hc := coefficient_bound hb
  unfold coefficient at hc
  linarith only [mul_le_mul_of_nonneg_left ha (mul_pos hp sx).le,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ |y-x| * secant b x by positivity)]

theorem test_lipschitz (hb : 4 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b*|test b y-test b x| ≤ 4*|y-x| * secant b x := by
  rw [test_difference hb hx hy]
  exact difference_bound hb hx hy abs_sin_le_abs

theorem secant_lipschitz (hb : 4 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b*|secant b y-secant b x| ≤ 4*|y-x| * secant b x := by
  rw [secant_difference hb hx hy]
  apply difference_bound hb hx hy
  rw [abs_sub_comm (cos _)]
  exact abs_cos_sub_cos_le _ _

end Borrowing
