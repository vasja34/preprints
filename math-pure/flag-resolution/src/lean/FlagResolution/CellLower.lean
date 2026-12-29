module

public import FlagResolution.Mass

/-! # A lower bound from the midpoint inequality -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set Filter Topology MeasureTheory

theorem increasing {F : ℝ → ℝ} {a : ℝ} (c : Continuous F)
    (h : ∀ x > a, ∃ v : ℝ, HasDerivAt F v x ∧ 0 ≤ v) :
    MonotoneOn F (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) c.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    obtain ⟨_,e,_⟩ := h x hx
    exact e.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    obtain ⟨_,e,p⟩ := h x hx
    rwa [e.deriv]

@[fun_prop] theorem cost_cont (a : ℝ) : Continuous (cost Q a) := by unfold cost; fun_prop
@[fun_prop] theorem mass_cont (a : ℝ) : Continuous (mass a) := by unfold mass; fun_prop

theorem cost_deriv (a x : ℝ) :
    HasDerivAt (cost Q a) (2*(φ x - φ (2*x-a))) x := by
  have u := ((gaussian_deriv x).const_mul 2).const_sub (Q a)
  have v := (gaussian_deriv (2*x-a)).comp x (((hasDerivAt_id' x).const_mul 2).sub_const a)
  convert u.add v using 1
  · rfl
  ring

theorem cost_mono {a : ℝ} (ha : 0 ≤ a) : MonotoneOn (cost Q a) (Ici a) := by
  apply increasing (cost_cont _)
  intro x hx
  exact ⟨_,cost_deriv a x,mul_nonneg (by norm_num)
    (sub_nonneg.mpr (phi_less (ha.trans hx.le) (by linarith)).le)⟩

theorem mass_deriv (a x : ℝ) : HasDerivAt (mass a) (g x) x :=
  (cum_deriv x).sub_const _

theorem mass_sq_deriv (a x : ℝ) :
    HasDerivAt (fun t => mass a t ^ 2) (2*mass a x*g x) x := by
  have d := (mass_deriv a x).pow 2
  norm_num at d
  exact d

theorem midpoint {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g x * g y ≤ curvature ((x+y)/2) := by
  have z := curv_nn (by linarith : 0 ≤ (x+y)/2)
  have d : x*y ≤ ((x+y)/2)^2 := by nlinarith [sq_nonneg (x-y)]
  have b : φ x * φ y ≤ φ ((x+y)/2)^2 := by
    unfold φ
    rw [mul_pow,mul_mul_mul_comm,← exp_add,sq c₀,sq (exp _),← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg (x-y)]))
      (mul_self_nonneg _)
  have w : (g x * g y)^2 ≤ curvature ((x+y)/2)^2 := by
    rw [mul_pow,g_sq hx,g_sq hy,curvature,curvature,curvature,mul_pow,mul_mul_mul_comm]
    exact mul_le_mul d b (mul_pos (phi_pos _) (phi_pos _)).le (sq_nonneg _)
  nlinarith

theorem reflected_integral (a x : ℝ) :
    (∫ t in a..x, curvature ((t+x)/2)) = 2*(φ ((a+x)/2) - φ x) := by
  have e (t : ℝ) : HasDerivAt (fun z => -2 * φ ((z+x)/2)) (curvature ((t+x)/2)) t := by
    have h := (phi_deriv ((t+x)/2)).comp t (((hasDerivAt_id' t).add_const x).div_const 2)
    convert h.const_mul (-2) using 1
    · rfl
    unfold curvature
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
    ((by fun_prop : Continuous (fun t => curvature ((t+x)/2))).intervalIntegrable a x),
    show (x+x)/2=x by ring]
  ring

theorem avg_mid {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) :
    mass a x * g x ≤ 2*(φ ((x+a)/2) - φ x) := by
  rw [mass_eq,← intervalIntegral.integral_mul_const,add_comm x a,← reflected_integral]
  apply intervalIntegral.integral_mono_on h (by exact
    (g_cont.mul continuous_const).intervalIntegrable _ _) (by exact
      (by fun_prop : Continuous (fun t => curvature ((t+x)/2))).intervalIntegrable _ _)
  exact fun t ht => midpoint (ha.trans ht.1) (ha.trans h)

theorem cell_lower {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    mass a b ^ 2 ≤ 4*cost Q a b := by
  have u : MonotoneOn (fun x => 4*cost Q a ((x+a)/2) - mass a x ^ 2) (Ici a) := by
    apply increasing (by fun_prop)
    intro x hx
    have d := (cost_deriv a ((x+a)/2)).comp x (((hasDerivAt_id' x).add_const a).div_const 2)
    have y := (d.const_mul 4).sub (mass_sq_deriv a x)
    refine ⟨_,y,?_⟩
    rw [show 2*((x+a)/2)-a = x by ring]
    linarith [avg_mid ha hx.le]
  have e := u (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have z : 4*cost Q a ((a+a)/2) - mass a a ^ 2 = 0 := by
    rw [show (a+a)/2=a by ring,mass,cost,show 2*a-a=a by ring]
    ring
  dsimp only at e
  rw [z] at e
  have t := cost_mono ha (mem_Ici.mpr (by linarith : a ≤ (b+a)/2))
    (mem_Ici.mpr h) (by linarith)
  linarith

end FlagResolution
