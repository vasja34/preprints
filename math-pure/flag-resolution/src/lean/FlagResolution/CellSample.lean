module

public import FlagResolution.CellUpper

/-! # Mean-value points for the cost and the mass -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Set

theorem cost_sample {a b : ℝ} (h : a < b) :
    ∃ x ∈ Icc a (2*b-a), cost Q a b = (b-a)^2 * curvature x := by
  let d := b-a
  have hpos : 0 < d := sub_pos.mpr h
  let F := fun x => Q x - Q (x+d)
  have k (x : ℝ) : HasDerivAt F (φ (x+d)-φ x) x := by
    have e := (gaussian_deriv (x+d)).comp x ((hasDerivAt_id' x).add_const d)
    have y := (gaussian_deriv x).sub e
    rw [show -φ x - -φ (x+d)*1 = φ (x+d)-φ x by ring] at y
    exact y
  obtain ⟨t,⟨l,r⟩,p⟩ := exists_hasDerivAt_eq_slope F (fun x => φ (x+d)-φ x) h
    (fun x _ => (k x).continuousAt.continuousWithinAt) (fun x _ => k x)
  obtain ⟨x,⟨e,f⟩,q⟩ := exists_hasDerivAt_eq_slope φ (fun x => -curvature x)
    (show t < t+d by linarith) phi_cont.continuousOn (fun x _ => phi_deriv x)
  refine ⟨x,⟨(l.trans e).le,by unfold d at f; linarith⟩,?_⟩
  rw [eq_div_iff (sub_pos.mpr h).ne'] at p
  rw [eq_div_iff (by linarith : t+d-t ≠ 0)] at q
  rw [← q] at p
  unfold F at p
  rw [show a+d=b by unfold d; ring,show b+d=2*b-a by unfold d; ring] at p
  unfold d at p
  unfold cost
  linarith

theorem mass_sample {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ x ∈ Icc a (2*b-a), mass a b ^ 2 = (b-a)^2 * curvature x := by
  obtain ⟨t,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope cum g h cum_cont.continuousOn
    (fun x _ => cum_deriv x)
  refine ⟨t,⟨l.le,by linarith⟩,?_⟩
  rw [eq_div_iff (sub_pos.mpr h).ne'] at e
  rw [mass,← e,mul_pow,g_sq (ha.trans l.le),mul_comm]

theorem endpoint_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    4*((b-a)^2 * curvature b) ≤ 9 * mass a b ^ 2 := by
  have u := right_mass ha h
  have v := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr h)) (g_nn b)) u 2
  rw [mul_pow,mul_pow,g_sq (ha.trans h),mul_pow] at v
  linarith

end FlagResolution
