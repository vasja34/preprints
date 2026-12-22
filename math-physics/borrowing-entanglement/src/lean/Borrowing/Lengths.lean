module

public import Borrowing.StepIntegral

@[expose] public section

/-! Squared lengths with varying finite probability weights. -/
noncomputable section
namespace Borrowing
open MeasureTheory Finset Set Real

def ray : Measure ℝ := volume.restrict (Ioi 0)

structure Shares (ι : Type*) [Fintype ι] where
  rate : ι → ℝ → ℝ
  nonneg : ∀ i x, 0 ≤ rate i x
  unit : ∀ x, ∑ i, rate i x = 1
  measurable : ∀ i, Measurable (rate i)

variable {ι : Type*} [Fintype ι]

def squareMix (a : Shares ι) (F : ι → ℝ → ℝ) (x : ℝ) :=
  ∑ i, a.rate i x * F i x ^ 2

theorem mix_nonneg (a : Shares ι) (F : ι → ℝ → ℝ) (x : ℝ) : 0 ≤ squareMix a F x :=
  sum_nonneg fun i _ => mul_nonneg (a.nonneg i x) (sq_nonneg _)

theorem mix_measurable (a : Shares ι) {F : ι → ℝ → ℝ} (h : ∀ i, Measurable (F i)) :
    Measurable (squareMix a F) :=
  measurable_fun_sum _ fun i _ => (a.measurable i).mul ((h i).pow_const _)

structure Within (a : Shares ι) (F : ι → ℝ → ℝ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  measurable : ∀ i, Measurable (F i)
  finite : Integrable (squareMix a F) ray
  bound : ∫ x, squareMix a F x ∂ray ≤ r^2

theorem square_add_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : ℝ) :
    (x+y)^2 ≤ (r+s)/r*x^2 + (r+s)/s*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (s*x-r*y)]

variable {a : Shares ι} {F G : ι → ℝ → ℝ} {r s : ℝ}

theorem Within.enlarge (h : Within a F r) (h' : r ≤ s) : Within a F s :=
  ⟨h.nonneg.trans h',h.measurable,h.finite,h.bound.trans (pow_le_pow_left₀ h.nonneg h' 2)⟩

theorem Within.add_pos (h : Within a F r) (k : Within a G s) (hr : 0 < r) (hs : 0 < s) :
    Within a (fun i x => F i x + G i x) (r+s) := by
  let P := fun x => (r+s)/r*squareMix a F x + (r+s)/s*squareMix a G x
  have hm : ∀ i, Measurable (fun x => F i x + G i x) :=
    fun i => (h.measurable i).add (k.measurable i)
  have hh : Integrable P ray := (h.finite.const_mul _).add (k.finite.const_mul _)
  have hb : squareMix a (fun i x => F i x + G i x) ≤ᵐ[ray] P := by
    apply Filter.Eventually.of_forall
    intro x
    simp only [P,squareMix,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    convert mul_le_mul_of_nonneg_left (square_add_bound hr hs (F i x) (G i x))
      (a.nonneg i x) using 1
    ring
  have hi := hh.mono_nonneg (mix_measurable a hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (mix_nonneg _ _)) hb
  refine ⟨by positivity,hm,hi,(integral_mono_ae hi hh hb).trans ?_⟩
  unfold P
  rw [integral_add (h.finite.const_mul _) (k.finite.const_mul _),
    integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left h.bound (by positivity : 0 ≤ (r+s)/r))
    (mul_le_mul_of_nonneg_left k.bound (by positivity : 0 ≤ (r+s)/s))).trans
  exact le_of_eq (by field_simp)

theorem Within.add (h : Within a F r) (k : Within a G s) :
    Within a (fun i x => F i x + G i x) (r+s) := by
  have hr := h.nonneg
  have hs := k.nonneg
  have he (ε : ℝ) (hε : 0 < ε) :
      Within a (fun i x => F i x + G i x) (r+s+ε) := by
    rw [show r+s+ε = r+ε/2+(s+ε/2) by ring]
    exact (h.enlarge (by linarith)).add_pos (k.enlarge (by linarith)) (by positivity) (by positivity)
  obtain ⟨_,hm,hi,_⟩ := he 1 one_pos
  refine ⟨by positivity,hm,hi,?_⟩
  suffices √(∫ x, squareMix a (fun i x => F i x + G i x) x ∂ray) ≤ r+s from
    (sqrt_le_iff.mp this).2
  exact le_of_forall_pos_le_add fun ε hε =>
    sqrt_le_iff.mpr ⟨by positivity,(he ε hε).bound⟩

theorem Within.neg (h : Within a F r) : Within a (fun i x => -F i x) r := by
  have he : squareMix a (fun i x => -F i x) = squareMix a F := by
    funext x
    simp [squareMix]
  exact ⟨h.nonneg,fun i => (h.measurable i).neg,he.symm ▸ h.finite,by rw [he]; exact h.bound⟩

theorem Within.sub (h : Within a F r) (k : Within a G s) :
    Within a (fun i x => F i x - G i x) (r+s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Within.scale (h : Within a F r) (t : ℝ) :
    Within a (fun i x => t*F i x) (|t| * r) := by
  have he : squareMix a (fun i x => t*F i x) = fun x => t^2*squareMix a F x := by
    funext x
    simp only [squareMix,mul_pow,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun i => (h.measurable i).const_mul t,?_,?_⟩
  · rw [he]
    exact h.finite.const_mul _
  rw [he,integral_const_mul,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

end Borrowing
