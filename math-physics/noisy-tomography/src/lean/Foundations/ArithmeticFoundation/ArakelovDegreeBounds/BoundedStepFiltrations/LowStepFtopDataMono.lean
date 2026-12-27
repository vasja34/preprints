-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem ioc_identity_low_step_ftop_data_mono (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem ioc_eq_add (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ioc_identity_low_step_ftop_data_mono, ih]
    push_cast
    ring_nf

theorem ioc_succ {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (eval_bound_in_proof : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (eval_bound_in_proof s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [ioc_identity_low_step_ftop_data_mono, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem LowStepFtopData.mono {x : L2Filtration L} {R R' : ℝ} (h : LowStepFtopData x R) (le : R ≤ R') : LowStepFtopData x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem LowStepFtopData.smul {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (ξ : ℝ≥0) : LowStepFtopData (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.value_eq_zero_radial_metric_action, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => const_eq_top_comp_step (by simpa using ha), fun a ha => const_eq_bot_comp_step ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [step_bound_in_proof hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem LowStepFtopData.lam_identity_low_step_ftop_data_mono {x : L2Filtration L} {R : ℝ≥0} (h : LowStepFtopData x R) : x.truncate R = x := by
  ext a
  rw [step_identity]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem LowStepFtopData.filter_le_b {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (hR : 0 ≤ R) (hm : totalRank L ≤ 1) : radius x ≤ R :=
  (sq_le_sq₀ (value_nonneg x) hR).1 <| (pow_bound_in_proof_matrix_identity (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem step_bound_in_proof_low_step_ftop_data_mono (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem LowStepFtopData.inl_bound {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) : LowStepFtopData (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((step_bound_in_proof_low_step_ftop_data_mono x hδ a).trans (h.high a (by linarith)).le)

theorem LowStepFtopData.range_inl_bound_low_step_ftop_data_mono {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := range_inl_bound x 0 hδ (R + δ).toNNReal
  rwa [((h.inl_bound hδ).mono (Real.le_coe_toNNReal _)).lam_identity_low_step_ftop_data_mono] at this

theorem LowStepFtopData.inl_bound_eq_ioc {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have normLePow : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [inl_bound_eq_step, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.inl_bound hδ).mono hK
  rw [integral_eq_ioc hδ (r := K) (fun a => by rw [normLePow, inl_bound_eq_step, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, normLePow]

theorem LowStepFtopData.step_ioc {x : L2Filtration L} {R φ ε δ : ℝ} (h : LowStepFtopData x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (eval_bound_in_proof : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalRank L + 2 * K * ε) := by
  have int := integrable_gt_step_dist_le_measure fin χ h₀ h₁
  have main := ioc_succ hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => strict_monotone_le (x.anti hab)) eval_bound_in_proof (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [le_top_ord_nonneg_le (x.step (-(K * δ))), padic_val_rat_nonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_identity_low_step_ftop_data_mono (hm : totalRank L = 1) (x : L2Filtration L) (c : ℝ) : dist (x.shift c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, integrable_on_eq_ioi, ← matrix_eq_pow, ← matrix_eq_pow, matrix_identity_real,
    matrix_identity_bounded_step_filtrations, matrix_identity_real, nat_abs_eq_add, hm]
  congr 1
  ring

theorem sub_le_dist_low_step_ftop_data_mono (hm : totalRank L = 1) (x y : L2Filtration L) : |x.firstMoment - y.firstMoment| ≤ dist x y := by
  have h := matrix_le_dist_distance_under_scaling (const 1) x y
  have e : radius (const 1 : L2Filtration L) = 1 := by
    rw [← Real.sqrt_sq (value_nonneg _), ← matrix_eq_pow, matrix_eq_mul, card_eq_c, hm]
    simp
  rwa [matrix_eq_mul, matrix_eq_mul, e, one_mul, one_mul, one_mul] at h

theorem dist_bound_low_step_ftop_data_mono (hm : totalRank L = 1) (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.shiftByNegFirstMoment (y.shift (-x.firstMoment)) y.shiftByNegFirstMoment
  have h₂ : dist x.shiftByNegFirstMoment (y.shift (-x.firstMoment)) = dist x y := dist_identity_matrix_identity x y _
  have h₃ : dist (y.shift (-x.firstMoment)) y.shiftByNegFirstMoment = |y.firstMoment - x.firstMoment| := by
    rw [← dist_identity_low_step_ftop_data_mono hm y.shiftByNegFirstMoment, shiftByNegFirstMoment, nat_abs_identity]
    congr 2
    ring
  have h₄ := sub_le_dist_low_step_ftop_data_mono hm y x
  rw [dist_comm] at h₄
  linarith

end L2Filtration
end ArithmeticProofFramework
