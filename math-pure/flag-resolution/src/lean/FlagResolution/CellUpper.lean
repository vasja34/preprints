module

public import FlagResolution.CellLower
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # An upper bound and comparison on the unbounded cell -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set Topology Filter

theorem g_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt g ((φ x - x^2*φ x)/(2*g x)) x :=
  (curv_deriv x).sqrt (curv_pos hx).ne'

theorem right_mass {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    2*(b-a)*g b ≤ 3*mass a b := by
  let F := fun x => 3*mass a x - 2*(x-a)*g x
  have x : MonotoneOn F (Ici a) := by
    apply increasing (by unfold F; fun_prop)
    intro t ht
    have p := ha.trans_lt ht
    have k := (mass_deriv a t).const_mul 3
    have u := (((hasDerivAt_id' t).sub_const a).const_mul 2).mul (g_deriv p)
    refine ⟨_,k.sub u,?_⟩
    have e : 0 < g t := g_pos p
    have f := g_sq p.le
    unfold curvature at f
    field_simp
    have j : 0 ≤ (t-a)*t^2*φ t := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)) (phi_pos _).le
    nlinarith [mul_nonneg ha (phi_pos t).le]
  have e := x (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have z : F a = 0 := by simp [F,mass]
  rw [z] at e
  exact sub_nonneg.mp e

theorem slope_upper {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    2*(φ b - φ (2*b-a)) ≤ 3*(b-a)*curvature b := by
  let u := -(1/2:ℝ)*(2*b-a)^2 + (1/2:ℝ)*b^2
  have r : φ (2*b-a) = φ b * exp u := by
    unfold φ u
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have l := mul_le_mul_of_nonneg_left (add_one_le_exp u) (phi_pos b).le
  rw [← r] at l
  unfold curvature
  unfold u at l
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h)) (phi_pos b).le]

theorem cell_upper {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    4*cost Q a b ≤ 9*mass a b ^ 2 := by
  let F := fun x => 9*mass a x ^ 2 - 4*cost Q a x
  have x : MonotoneOn F (Ici a) := by
    apply increasing (by unfold F; fun_prop)
    intro t ht
    refine ⟨_,((mass_sq_deriv a t).const_mul 9).sub ((cost_deriv a t).const_mul 4),?_⟩
    have d := mul_le_mul_of_nonneg_right (right_mass ha ht.le) (g_nn t)
    have e := slope_upper ha ht.le
    rw [← g_sq (ha.trans ht.le)] at e
    linarith
  have e := x (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have z : F a = 0 := by
    unfold F mass cost
    rw [show 2*a-a=a by ring]
    ring
  rw [z] at e
  exact sub_nonneg.mp e

theorem cost_limit (a : ℝ) : Tendsto (cost Q a) atTop (𝓝 (Q a)) := by
  have x : Tendsto (fun t : ℝ => 2*t-a) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop a] with t ht; dsimp; linarith)
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have u := ((gaussian_zero.const_mul 2).const_sub (Q a)).add (gaussian_zero.comp x)
  simpa only [mul_zero,sub_zero,add_zero] using! u

theorem mass_limit (a : ℝ) : Tendsto (mass a) atTop (𝓝 (remainder a)) :=
  cum_limit.sub_const _

theorem last_lower {a : ℝ} (ha : 0 ≤ a) : remainder a ^ 2 ≤ 4*Q a := by
  apply le_of_tendsto_of_tendsto ((mass_limit a).pow 2) ((cost_limit a).const_mul 4)
  filter_upwards [eventually_ge_atTop a] with b h
  exact cell_lower ha h

theorem last_upper {a : ℝ} (ha : 0 ≤ a) : 4*Q a ≤ 9*remainder a ^ 2 := by
  apply le_of_tendsto_of_tendsto ((cost_limit a).const_mul 4) (((mass_limit a).pow 2).const_mul 9)
  filter_upwards [eventually_ge_atTop a] with b h
  exact cell_upper ha h

end FlagResolution
