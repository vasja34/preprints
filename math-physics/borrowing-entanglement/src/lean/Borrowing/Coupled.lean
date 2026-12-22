module

public import Borrowing.Lengths

@[expose] public section

/-! A product of two allocation densities has the two original marginals. -/
noncomputable section
namespace Borrowing
open MeasureTheory Finset Set Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (a : Shares ι) (b : Shares κ)

def coupled : Shares (ι × κ) where
  rate ij x := a.rate ij.1 x * b.rate ij.2 x
  nonneg ij x := mul_nonneg (a.nonneg _ _) (b.nonneg _ _)
  unit x := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,b.unit,mul_one,a.unit]
  measurable ij := (a.measurable _).mul (b.measurable _)

theorem left_mix (f : ι → ℝ → ℝ) :
    squareMix (coupled a b) (fun ij => f ij.1) = squareMix a f := by
  funext x
  simp only [squareMix,coupled,Fintype.sum_prod_type,← sum_mul,← mul_sum,b.unit,mul_one]

theorem right_mix (f : κ → ℝ → ℝ) :
    squareMix (coupled a b) (fun ij => f ij.2) = squareMix b f := by
  funext x
  simp only [squareMix,coupled,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← sum_mul,a.unit,one_mul]

theorem constant_mix (f : ℝ → ℝ) :
    squareMix a (fun _ => f) = fun x => f x ^ 2 := by
  funext x
  simp only [squareMix,← sum_mul,a.unit,one_mul]

variable {r : ℝ}
theorem within_constant {f : ℝ → ℝ} (hr : 0 ≤ r) (hm : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) ray) (h : ∫ x, f x ^ 2 ∂ray ≤ r^2) :
    Within a (fun _ => f) r := by
  refine ⟨hr,fun _ => hm,?_,?_⟩
  · rwa [constant_mix]
  rwa [constant_mix]

theorem within_left {f : ι → ℝ → ℝ} (h : Within a f r) :
    Within (coupled a b) (fun ij => f ij.1) r := by
  refine ⟨h.nonneg,fun ij => h.measurable ij.1,?_,?_⟩
  · rw [left_mix]
    exact h.finite
  rw [left_mix]
  exact h.bound

theorem within_right {f : κ → ℝ → ℝ} (h : Within b f r) :
    Within (coupled a b) (fun ij => f ij.2) r := by
  refine ⟨h.nonneg,fun ij => h.measurable ij.2,?_,?_⟩
  · rw [right_mix]
    exact h.finite
  rw [right_mix]
  exact h.bound

def mixtureMean (f : ι → ℝ → ℝ) (x : ℝ) := ∑ i, a.rate i x * f i x

theorem mixed_distance (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) (x : ℝ) :
    squareMix (coupled a b) (fun ij t => f ij.1 t - g ij.2 t) x =
    squareMix a f x + squareMix b g x - 2*(mixtureMean a f x * mixtureMean b g x) := by
  rw [← left_mix a b f,← right_mix a b g]
  simp only [squareMix,mixtureMean,coupled,Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Borrowing
