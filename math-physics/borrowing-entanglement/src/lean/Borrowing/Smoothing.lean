module

public import Borrowing.Tent

@[expose] public section

/-! L¹ control by local translation. The error is integrated on the product first. -/
noncomputable section
namespace Borrowing
open Real Set MeasureTheory Filter Topology
variable {h c : ℝ} {f g : ℝ → ℝ}

def variation (f g : ℝ → ℝ) := ∫ x, |f x-g x|
def smoothRank (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t, tentKernel h t * f (x-t)

theorem variation_nonneg (f g : ℝ → ℝ) : 0 ≤ variation f g := integral_nonneg fun _ => abs_nonneg _
theorem variation_symm (f g : ℝ → ℝ) : variation f g = variation g f := by
  unfold variation
  exact integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)

theorem variation_triangle {q : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hq : Integrable q) : variation f q ≤ variation f g + variation g q := by
  have ha : Integrable (fun x => |f x-g x|) := (hf.sub hg).abs
  have hb : Integrable (fun x => |g x-q x|) := (hg.sub hq).abs
  unfold variation
  rw [← integral_add ha hb]
  exact integral_mono (hf.sub hq).abs (ha.add hb) fun _ => abs_sub_le _ _ _

theorem smooth_integrable (hf : Integrable f) (h : ℝ) : Integrable (smoothRank h f) :=
  Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (kernel_integrable h) hf

theorem smooth_total (hf : Integrable f) (hh : 0 < h) :
    (∫ x, smoothRank h f x) = ∫ x, f x := by
  have ht := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (kernel_integrable h) hf
  rw [kernel_unit hh] at ht
  exact ht.trans (one_mul _)

theorem smooth_nonneg (hf : 0 ≤ f) (hh : 0 < h) : 0 ≤ smoothRank h f := fun _ =>
  integral_nonneg fun t => mul_nonneg (kernel_nonnegative hh t) (hf _)

theorem smooth_flip (h x : ℝ) (f : ℝ → ℝ) :
    smoothRank h f x = ∫ t, f t*tentKernel h (x-t) := by
  rw [smoothRank,← integral_sub_left_eq_self (fun t => f t*tentKernel h (x-t)) volume x]
  simp only [sub_sub_cancel,mul_comm]

theorem pointwise_smoothed (hf : Integrable f) (hh : 0 < h) (x : ℝ) :
    |f x-smoothRank h f x| ≤ ∫ t, |f x*tentKernel h t - tentKernel h t*f (x-t)| := by
  have ha := (kernel_integrable h).const_mul (f x)
  have hb : Integrable (fun t => tentKernel h t*f (x-t)) :=
    (hf.comp_sub_left x).bdd_mul (kernel_integrable h).aestronglyMeasurable
      (Eventually.of_forall fun t => (norm_eq_abs _).le.trans (kernel_bound hh t))
  have he := norm_integral_le_integral_norm (μ:=volume)
    (fun t => f x*tentKernel h t - tentKernel h t*f (x-t))
  rw [integral_sub ha hb,integral_const_mul,kernel_unit hh,mul_one] at he
  simpa only [norm_eq_abs,smoothRank] using he

theorem smoothing_bound (hf : Integrable f) (hh : 0 < h)
    (hu : ∀ t, |t| ≤ h → shiftVariation f t ≤ c) :
    variation f (smoothRank h f) ≤ c := by
  let D := fun x t => |f x*tentKernel h t - tentKernel h t*f (x-t)|
  have ha := hf.mul_prod (kernel_integrable h)
  have hb := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (kernel_integrable h) hf
  have hi : Integrable (Function.uncurry D) (volume.prod volume) := (ha.sub hb).abs
  apply (integral_mono (hf.sub (smooth_integrable hf h)).abs hi.integral_prod_left
    (pointwise_smoothed hf hh)).trans
  change (∫ x, ∫ t, D x t) ≤ _
  rw [integral_integral_swap hi]
  have he : ∀ t, (∫ x, D x t) ≤ tentKernel h t*c := by
    intro t
    have hd : ∀ x, D x t = tentKernel h t*|f x-f (x-t)| := by
      intro x
      dsimp only [D]
      rw [mul_comm (f x),← mul_sub,abs_mul,abs_of_nonneg (kernel_nonnegative hh _)]
    simp only [hd,integral_const_mul]
    rcases le_total |t| h with ht|ht
    · exact mul_le_mul_of_nonneg_left (hu t ht) (kernel_nonnegative hh _)
    simp only [kernel_off ht,zero_mul,le_refl]
  apply (integral_mono hi.integral_prod_right ((kernel_integrable h).mul_const c) he).trans
  rw [integral_mul_const,kernel_unit hh,one_mul]

end Borrowing
