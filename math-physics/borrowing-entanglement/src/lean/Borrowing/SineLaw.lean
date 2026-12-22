module

public import Borrowing.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The reference moments and their normalization by the fundamental theorem of calculus. -/
noncomputable section
namespace Borrowing
open Real intervalIntegral Filter Topology

def density (x : ℝ) := 2*sin (π*x)^2
def integralLaw (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, density x*f x
def cosineMoment (k : ℕ) := integralLaw (fun x => cos (π*x)^k)

theorem continuous_density : Continuous density := by unfold density; fun_prop

theorem total_density : (∫ x in (0:ℝ)..1, density x) = 1 := by
  unfold density
  rw [integral_const_mul,integral_comp_mul_left (fun x => sin x ^ 2) pi_ne_zero,
    integral_sin_sq,smul_eq_mul,mul_zero,mul_one,sin_zero,sin_pi]
  field_simp
  ring

theorem cosine_zero : cosineMoment 0 = 1 := by
  simpa only [cosineMoment,integralLaw,pow_zero,mul_one] using total_density

theorem polynomial_trig (k : ℕ) (x : ℝ) :
    3*cos x*cos x^k-k*sin x^2*cos x^(k-1) =
      ((k:ℝ)+3)*cos x^(k+1) - k*cos x^(k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    linear_combination -((k:ℝ)+1)*cos x^k * sin_sq_add_cos_sq x

theorem primitive_density (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => 2*sin (π*t)^3*cos (π*t)^k)
    (π*(((k:ℝ)+3)*(density x*cos (π*x)^(k+1))-k*(density x*cos (π*x)^(k-1)))) x := by
  have hp := (hasDerivAt_id' x).const_mul π
  have ha := (hp.sin.pow 3).const_mul 2
  have ht := ha.fun_mul (hp.cos.pow k)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,mul_one] at ht
  convert ht using 1
  unfold density
  linear_combination -2*π*sin (π*x)^2 * polynomial_trig k (π*x)

theorem cosine_recurrence (k : ℕ) :
    ((k:ℝ)+3)*cosineMoment (k+1) = k*cosineMoment (k-1) := by
  have hc (j : ℕ) : Continuous (fun x => density x*cos (π*x)^j) :=
    continuous_density.mul (by fun_prop)
  have hl := continuous_const (y:=(k:ℝ)+3) |>.fun_mul (hc (k+1))
  have hr := continuous_const (y:=(k:ℝ)) |>.fun_mul (hc (k-1))
  have hi := integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun x _ => primitive_density k x)
    ((continuous_const.mul (hl.sub hr)).intervalIntegrable 0 1)
  simp only [mul_one,mul_zero,sin_pi,sin_zero,zero_pow (by decide : 3 ≠ 0),
    zero_mul,sub_zero] at hi
  rw [integral_const_mul,integral_sub (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left pi_ne_zero)

theorem cosine_limits {m : ℕ} {r p : Spectrum m} {w : Sequence}
    (hg : 0 < gap r p) (h : optimalAt w r p) (k : ℕ) :
    Tendsto (fun n => trigMoment (margin (n+1)) (w n) k) atTop (𝓝 (cosineMoment k)) :=
  trig_limit hg h _ cosine_zero cosine_recurrence k

end Borrowing
