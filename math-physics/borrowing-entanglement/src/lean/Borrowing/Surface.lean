module

public import Borrowing.StepIntegral

@[expose] public section

/-! Area substitutions and the comparison on the ordered length chamber.
The first five identities adapt the earlier uniform-copy calculation. -/
noncomputable section
namespace Borrowing
def surfaceArea (x y z : ℝ) := x*y/2-3*z^2/4
theorem fiber_reduction (x y z : ℝ) :
    surfaceArea x (y-3*(z-x)) x = surfaceArea x y z + 3*(z-x)^2/4 := by unfold surfaceArea; ring
theorem graph_reduction (x y z : ℝ) (t : ℝ) (ht : t=5*z-2*(x+y)) :
    surfaceArea (x-6*t) (y-6*t) (z-5*t) = surfaceArea x y z + 3*t^2/4 := by
  rw [ht]; unfold surfaceArea; ring
theorem nef_after (a b z t : ℝ) (hab : a ≤ b) (hu : z ≤ b/3+a/2)
    (ht : t=5*z-2*(a+b)) :
    0 ≤ z-5*t ∧ z-5*t ≤ a-6*t ∧ a-6*t ≤ b-6*t ∧
    5*(z-5*t) = 2*((a-6*t)+(b-6*t)) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem kernel_comparison (a b z : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : z ≤ b/3+a/2) :
    3 * (max 0 (5*z-2*(a+b)))^2/4 ≤
    ((max 0 (3*z-a-b))^2-(max 0 (3*z-b-2*a))^2)/4 := by
  rw [max_eq_left (show 3*z-b-2*a ≤ 0 by linarith)]
  by_cases h : 5*z-2*(a+b) ≤ 0
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (max 0 (3*z-a-b))]
  · have g : 3*(5*z-2*(a+b)) ≤ 3*z-a-b := by linarith
    rw [max_eq_right (le_of_not_ge h), max_eq_right (show 0 ≤ 3*z-a-b by linarith)]
    nlinarith [mul_self_le_mul_self (show 0 ≤ 3*(5*z-2*(a+b)) by linarith) g,
      sq_nonneg (5*z-2*(a+b))]
theorem area_witness :
    (max (0:ℚ) (3*(3/4)-2))^2/4 - 3*(max (0:ℚ) (5*(3/4)-4))^2/4 = 1/64 := by
  norm_num [max_def]

def baseArea (a b z : ℝ) := surfaceArea a b z + 3*(max 0 (z-a))^2/4
def equalArea (a b z : ℝ) :=
  if z ≤ 0 then a*b/2 else if (a+b)/2 ≤ z then 0 else
    baseArea a b z + ((max 0 (3*z-a-b))^2-(max 0 (3*z-b-2*a))^2)/4
def mixedArea (a b z : ℝ) :=
  if z ≤ 0 then a*b/2 else if b/3+a/2 ≤ z then 0 else
    baseArea a b z + 3*(max 0 (5*z-2*(a+b)))^2/4

theorem area_order {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (z : ℝ) :
    mixedArea a b z ≤ equalArea a b z := by
  unfold mixedArea equalArea
  by_cases hd : z ≤ 0
  · simp [hd]
  simp only [ite_eq_right hd]
  by_cases hu : b/3+a/2 ≤ z
  · rw [ite_eq_left hu]
    split
    · exact le_rfl
    rw [max_eq_right (by linarith : 0 ≤ 3*z-a-b),baseArea,surfaceArea]
    rcases le_total z a with h|h
    · rw [max_eq_left (by linarith : z-a ≤ 0),max_eq_left (by linarith : 3*z-b-2*a ≤ 0)]
      linarith only [sq_nonneg (a-b),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans hb))]
    rw [max_eq_right (sub_nonneg.mpr h)]
    rcases le_total (3*z-b-2*a) 0 with he|he
    · rw [max_eq_left he]
      linarith only [sq_nonneg (3*z-b-2*a)]
    rw [max_eq_right he]
    exact le_of_eq (by ring)
  rw [ite_eq_right hu,ite_eq_right (by linarith : ¬(a+b)/2 ≤ z)]
  exact add_le_add_right (kernel_comparison a b z ha hb (le_of_not_ge hu)) _

def rankExcess (a b z : ℝ) := 2*(equalArea a b z - mixedArea a b z)/(a*b)

theorem excess_positive_box {a b z : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1.02)
    (hz : 0.74 ≤ z) (hz' : z ≤ 0.76) : 3/200 ≤ rankExcess a b z := by
  have hp : 0 < a*b := mul_pos (by linarith) (by linarith)
  rw [rankExcess,equalArea,mixedArea,ite_eq_right (by linarith : ¬ z ≤ 0),
    ite_eq_right (by linarith : ¬ z ≤ 0),ite_eq_right (by linarith : ¬(a+b)/2 ≤ z),
    ite_eq_right (by linarith : ¬b/3+a/2 ≤ z),max_eq_right (by linarith : 0 ≤ 3*z-a-b),
    max_eq_left (by linarith : 3*z-b-2*a ≤ 0),
    max_eq_left (by linarith : 5*z-2*(a+b) ≤ 0),le_div_iff₀ hp]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.18)
    (by linarith : 0.18 ≤ 3*z-a-b) 2,mul_le_mul (hab.trans hb) hb (by linarith) (by norm_num)]

theorem excess_example : rankExcess 1 1 (3/4) = 1/32 := by
  norm_num [rankExcess,equalArea,mixedArea,max_def,baseArea,surfaceArea]

open MeasureTheory
theorem expected_strict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b z : Ω → ℝ) (ord : ∀ᵐ x ∂μ, 0 < a x ∧ a x ≤ b x)
    (hi : Integrable (fun x => rankExcess (a x) (b x) (z x)) μ)
    {S : Set Ω} (hs : MeasurableSet S) (hp : 0 < μ.real S)
    (hb : ∀ x ∈ S, 1 ≤ a x ∧ b x ≤ 1.02 ∧ 0.74 ≤ z x ∧ z x ≤ 0.76) :
    0 < ∫ x, rankExcess (a x) (b x) (z x) ∂μ := by
  have h : S.indicator (fun _ => (3:ℝ)/200) ≤ᵐ[μ] fun x => rankExcess (a x) (b x) (z x) := by
    filter_upwards [ord] with x hx
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      obtain ⟨h1,h2,h3,h4⟩ := hb x h
      exact excess_positive_box h1 hx.2 h2 h3 h4
    rw [Set.indicator_of_notMem h]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (area_order hx.1.le hx.2 _)))
      (mul_nonneg hx.1.le (hx.1.le.trans hx.2))
  apply lt_of_lt_of_le _ (integral_mono_ae ((integrable_const _).indicator hs) hi h)
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
  positivity

end Borrowing
