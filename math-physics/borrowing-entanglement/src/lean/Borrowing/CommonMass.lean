module

public import Borrowing.Smoothing

@[expose] public section

/-! For nonnegative densities, convergence of values and total masses suffices. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Filter Topology
variable {f g : ℝ → ℝ}

theorem common_integrable (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => min (f x) (g x)) := hf.inf hg

theorem common_mass (hf : Integrable f) (hg : Integrable g) :
    variation f g = (∫ x, f x)+(∫ x, g x)-2*∫ x, min (f x) (g x) := by
  have he (x : ℝ) : |f x-g x| = f x+g x-2*min (f x) (g x) := by
    rcases le_total (f x) (g x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  simp only [variation,he]
  rw [integral_sub (f:=fun x => f x+g x) (hf.add hg)
    ((common_integrable hf hg).const_mul _),integral_add hf hg,integral_const_mul]

theorem common_limit {F : ℕ → ℝ → ℝ}
    (hF : ∀ n, Integrable (F n)) (h : ∀ n, 0 ≤ F n)
    (hg : Integrable g) (hp : 0 ≤ g)
    (hm : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, g x)))
    (he : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => variation (F n) g) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ x, min (F n x) (g x)) atTop (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_of_dominated_convergence g (fun n =>
      (common_integrable (hF n) hg).aestronglyMeasurable) hg
    · intro n
      exact Eventually.of_forall fun x =>
        (norm_eq_abs _).le.trans ((abs_of_nonneg (le_min (h n x) (hp x))).le.trans (min_le_right _ _))
    exact Eventually.of_forall fun x => by
      simpa only [min_self] using (he x).min (tendsto_const_nhds (x:=g x))
  simp only [common_mass (hF _) hg]
  have hl := (hm.add_const (∫ x, g x)).sub (ht.const_mul 2)
  rw [two_mul,sub_self] at hl
  exact hl

end Borrowing
