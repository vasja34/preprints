-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.RangeEqMax

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

theorem cos_sin_eq_sin_sub_bound (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, cosSin θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold cosSin
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem cos_sin_eq_zero_sub_bound (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, cosSin θ p = 0 := by
  simp [cos_sin_eq_sin_sub_bound]

theorem cos_sin_eq_mul (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, cosSin θ p = 2 * p 1 := by
  rw [cos_sin_eq_sin_sub_bound]; simp; ring

theorem cos_sin_eq_mul_sub_bound (p : EuclideanPlane) : ∫ θ in π..2 * π, cosSin θ p = -(2 * p 1) := by
  rw [cos_sin_eq_sin_sub_bound]; simp; ring

theorem cos_sin_eq_sin (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, cosSin θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_pow]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, cosSin]
  linear_combination -sin θ * h1 + cos θ * h2

theorem cos_sin_eq_norm (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |cosSin θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := cos_sin_eq_sin d
  have hper : Function.Periodic (fun θ => |cosSin θ d|) π := fun θ => by
    simp only [cos_sin_identity_range_eq_max, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have hcongrImpl : ∫ θ in φ..φ + π, |cosSin θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [hcongrImpl, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem max_eq_sin (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (cosSin θ p) (cosSin θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (cosSin θ p) (cosSin θ q) = (cosSin θ (p + q) + |cosSin θ (p - q)|) / 2 := fun θ => by
    rw [cos_sin_identity_convex_hull_perimeters, cos_sin_identity]
    rcases le_total (cosSin θ p) (cosSin θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_gt_cos_sin _).intervalIntegrable _ _)
    ((continuous_gt_cos_sin _).abs.intervalIntegrable _ _), cos_sin_eq_norm, cos_sin_eq_sin_sub_bound, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem max_eq_dist (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (cosSin θ p) (cosSin θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (cosSin θ p) (cosSin θ q) :=
    (continuous_gt_cos_sin p).max (continuous_gt_cos_sin q)
  have h1 := max_eq_sin p q 0
  have h2 := max_eq_sin p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem mul_eq_integral_sub_bound {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * sinInProof K = (∫ θ in a..a + π, value_eq_zero_range K θ) + ∫ θ in a + π..a + π + π, value_eq_zero_range K θ := by
  have hc := continuous_in_proof_range_eq_max hK
  have h := (periodic_in_proof K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), sinInProof, h, add_assoc,
    ← two_mul π]
  ring

theorem mul_eq_integral {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * sinInProof K = ∫ θ in (0 : ℝ)..0 + π, (value_eq_zero_range K θ + value_eq_zero_range K (θ + π)) := by
  have hc := continuous_in_proof_range_eq_max hK
  rw [mul_eq_integral_sub_bound hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (value_eq_zero_range K) π]

theorem integral_bound_sub_bound {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_identity_sub_bound {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem mul_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_bound_sub_bound hab continuous_const hf h

theorem add_bound_sub_bound {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlane) (δ : ℝ)
    (h : ∀ θ, value_eq_zero_range K θ ≤ value_eq_zero_range K' θ + cosSin θ p + δ) : sinInProof K ≤ sinInProof K' + π * δ := by
  have hc := continuous_in_proof_range_eq_max hK'
  have hp := continuous_gt_cos_sin p
  have hint := integral_bound_sub_bound two_pi_pos.le (continuous_in_proof_range_eq_max hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), cos_sin_eq_zero_sub_bound,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold sinInProof
  linarith

theorem sub_bound_convex_hull_perimeters {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, value_eq_zero_range A θ - value_eq_zero_range B θ ≤ value_eq_zero_range C θ - value_eq_zero_range D θ) : sinInProof A - sinInProof B ≤ sinInProof C - sinInProof D := by
  have hint := integral_bound_sub_bound two_pi_pos.le ((continuous_in_proof_range_eq_max hA).fun_sub (continuous_in_proof_range_eq_max hB))
    ((continuous_in_proof_range_eq_max hC).fun_sub (continuous_in_proof_range_eq_max hD)) fun θ _ => h θ
  rw [integral_sub ((continuous_in_proof_range_eq_max hA).intervalIntegrable _ _) ((continuous_in_proof_range_eq_max hB).intervalIntegrable _ _),
    integral_sub ((continuous_in_proof_range_eq_max hC).intervalIntegrable _ _) ((continuous_in_proof_range_eq_max hD).intervalIntegrable _ _)] at hint
  unfold sinInProof
  linarith

end ArithmeticProofFramework.FlatRealization.SinCosTheory
