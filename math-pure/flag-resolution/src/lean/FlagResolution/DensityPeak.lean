module

public import FlagResolution.Radial

/-! # Maximum of the density of the logarithm of the radius -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set

def logWeight (r : ℝ) := radialWeight r * r
def peak := 6 * √3 * φ (√3)

theorem peak_pos : 0 < peak := mul_pos (by positivity) (phi_pos _)

theorem log_deriv (r : ℝ) :
    HasDerivAt logWeight (2*r^2*φ r*(3-r^2)) r := by
  have d := ((((hasDerivAt_id' r).pow 2).const_mul 2).mul (phi_deriv r)).mul (hasDerivAt_id' r)
  convert d using 1
  · rfl
  simp only [Pi.pow_apply,Pi.mul_apply]
  ring

theorem weight_peak (r : ℝ) (hr : 0 ≤ r) : logWeight r ≤ peak := by
  have p : 0 < √(3:ℝ) := by positivity
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have e : peak = logWeight (√3) := by
    rw [peak,logWeight,radialWeight,s]
    ring
  rw [e]
  have cont : Continuous logWeight := continuous_iff_continuousAt.mpr
    fun r => (log_deriv r).continuousAt
  rcases le_total r (√3) with l | l
  · have t : MonotoneOn logWeight (Icc 0 (√3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
      · exact fun x _ => (log_deriv x).differentiableAt.differentiableWithinAt
      intro x hx
      obtain ⟨a,b⟩ := show x ∈ Icc 0 (√3) from interior_subset hx
      rw [(log_deriv _).deriv]
      exact mul_nonneg (weight_nn _) (by nlinarith)
    exact t ⟨hr,l⟩ ⟨p.le,le_rfl⟩ l
  · have t : AntitoneOn logWeight (Ici (√3)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) cont.continuousOn
      · exact fun x _ => (log_deriv x).differentiableAt.differentiableWithinAt
      intro x hx
      have h : √3 ≤ x := interior_subset hx
      rw [(log_deriv _).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (weight_nn _) (by nlinarith)
    exact t le_rfl l l

end FlagResolution
