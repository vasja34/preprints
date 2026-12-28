module

public import PathFactorization.Measurement

/-! Certified compensation for the full admissible interval of the unknown covariance.
The two tests share the same step and the same lower bound for the gain. -/
@[expose] public section
noncomputable section
namespace PathFactorization
namespace Mask

def h : ℝ := 3/2
def eta : ℝ := 1/128
def point (k : ℝ) : ℝ := (√h-k)/(h-k)
def step : ℝ := 1/100000
def base (k : ℝ) : ℝ := 2+point k ^ 2
def saving : ℝ := 1/1000000000

theorem root_bounds : 61/50 < √h ∧ √h < 5/4 := by
  have hs := Real.sq_sqrt (show 0 ≤ h by unfold h; norm_num)
  have hp := Real.sqrt_nonneg h
  unfold h at hs
  constructor <;> unfold h at * <;> nlinarith

variable {k : ℝ} (hk : 0 ≤ k) (ht : k ≤ 1/2)

include ht in
theorem denominator : 1 ≤ h-k := by unfold h; linarith

include ht in
theorem point_identity : k+(h-k)*point k = √h := by
  unfold point
  rw [mul_div_cancel₀ _ (show h-k ≠ 0 by linarith [denominator ht])]
  ring

include hk ht in
theorem point_bounds : 18/25 < point k ∧ point k ≤ 5/6 := by
  have hp : 0 < h-k := by linarith [denominator ht]
  rw [point,lt_div_iff₀ hp,div_le_iff₀ hp]
  have hb := root_bounds
  unfold h at *
  constructor <;> linarith

include hk ht in
theorem base_bound : base k ≤ 8/3 := by
  obtain ⟨hx,_⟩ := point_bounds hk ht
  have he := point_identity ht
  have h₁ : h*point k ≤ √h := by nlinarith [(point_bounds hk ht).2]
  have hp : 0 ≤ h := by unfold h; norm_num
  have hs := pow_le_pow_left₀ (show 0 ≤ h*point k by nlinarith) h₁ 2
  rw [Real.sq_sqrt hp] at hs
  unfold base
  unfold h at hs
  nlinarith

structure Gain (k u v s J : ℝ) : Prop where
  uPos : 0 ≤ u
  uTop : u ≤ 1
  sPos : 0 ≤ s
  sTop : s ≤ 3/2
  balance : k*u + (h-k)*s = v
  strict : 1/10000 ≤ 2*u + point k*s - J

def extra (k : ℝ) := k*(1-k)/(h-k)

include ht in
theorem large_gain (hb : 21/50 ≤ k) :
    Gain k k h (1 + extra k) (1 + point k) := by
  have hk' : 0 ≤ k := by linarith
  have hd : 0 < h-k := by linarith [denominator ht]
  have hs : 0 ≤ extra k := div_nonneg (mul_nonneg hk' (by linarith)) hd.le
  have hj : extra k ≤ 1/2 := by
    rw [extra,div_le_iff₀ hd]
    nlinarith [denominator ht,sq_nonneg (k-1/2)]
  have he : 203/900 ≤ extra k := by
    rw [extra,le_div_iff₀ hd,h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht)]
  refine ⟨hk',by linarith,by linarith,by linarith,?_,?_⟩
  · rw [extra,mul_add,mul_div_cancel₀ _ hd.ne']
    ring
  have hm := mul_le_mul (point_bounds hk' ht).1.le he (by norm_num)
    (show 0 ≤ point k by linarith [(point_bounds hk' ht).1])
  linarith

def discount (k l : ℝ) := (l+eta/4)/(h-k)

include hk in
theorem small_gain (hb : k ≤ 21/50) {l : ℝ} (hl : 7*eta/2 ≤ l) (hm : l ≤ 1) :
    Gain k 1 (h-l-eta/4) (1-discount k l) (2+point k*(1-l)) := by
  have ht' : k ≤ 1/2 := by linarith
  have hd : 0 < h-k := by linarith [denominator ht']
  have hj : 0 ≤ discount k l := by
    apply div_nonneg _ hd.le
    unfold eta at *
    linarith
  have hx : discount k l ≤ 1 := by
    rw [discount,div_le_iff₀ hd]
    unfold h eta
    linarith
  have he : 1/6400 ≤ l - discount k l := by
    rw [le_sub_comm,discount,div_le_iff₀ hd]
    unfold h eta at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ l by linarith)]
  refine ⟨by norm_num,le_rfl,by linarith,by linarith,?_,?_⟩
  · rw [discount,mul_sub,mul_div_cancel₀ _ hd.ne']
    ring
  have hm' := mul_le_mul (point_bounds hk ht').1.le he (by norm_num)
    (show 0 ≤ point k by linarith [(point_bounds hk ht').1])
  linarith

include hk ht in
theorem invariant_floor {r a b : ℝ} (ha : 1 ≤ a) (hr : a ≤ r)
    (hb : √h ≤ k*r+(h-k)*b) : base k ≤ r^2+a^2+b^2 := by
  have hp : 0 < h-k := by linarith [denominator ht]
  have hx := point_bounds hk ht
  have h₁ : -(r-1) ≤ b-point k := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [point_identity ht,mul_nonneg (show 0 ≤ h-k-k by linarith [denominator ht])
      (show 0 ≤ r-1 by linarith)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ point k by linarith [hx.1])
  unfold base
  nlinarith [sq_nonneg (b-point k),sq_nonneg (r-1),sq_nonneg (a-1),
    mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-point k by linarith [hx.2])]

end Mask
end PathFactorization
