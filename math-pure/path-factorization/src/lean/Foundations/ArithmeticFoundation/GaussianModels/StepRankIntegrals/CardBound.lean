-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AlgebraMapIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

theorem antitone_gt_card_bound {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_mul_card_bound {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have is_integral_iff : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub is_integral_iff) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) is_integral_iff, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have bottomImpl := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top bottomImpl
  linarith

theorem integral_le_b_card_bound {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_mul_card_bound mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_gt_card_bound hm).intervalIntegrable,
    step_eq_ioc hc' hc (antitone_gt_card_bound hm), intervalIntegral.integral_div]
  linarith

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def integralIdentityCardBound (n : T.Sub ι) (t : ℝ) : ℝ := T.toLatticeSystem.logIndex (n ⊓ T.scale (-t) (T.o.pow ι))

private theorem inf_mem_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.scale t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (h_s_tendsto_mem t (T.pow_mem ι))

private theorem monotone_in_proof_card_bound (hn : n ∈ T.L ι) : Monotone (integralIdentityCardBound n) := fun _ _ h =>
  integral_identity_bound (inf_mem_mem hn _) (inf_mem_mem hn _) (inf_le_inf_left n (sub_add_cancel_sub_nonneg_le (neg_le_neg h) h_ss_identity_mem))

private theorem sub_bound_card_bound (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.scale (-t) S ≤ n) (hφ : 0 ≤ φ) : T.normLeN S φ ≤ integralIdentityCardBound n t - integralIdentityCardBound n (t - φ) := by
  have low : T.scale (-(t - φ)) (T.o.pow ι) ≤ T.scale (-t) (T.o.pow ι) := sub_add_cancel_sub_nonneg_le (by linarith) h_ss_identity_mem
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone_in_proof_card_bound hn (sub_le_self t hφ))) ?_
  rw [integralIdentityCardBound, integralIdentityCardBound, ← rel_eq_enn_real_exists_is_lub (inf_mem_mem hn _) (inf_mem_mem hn _) (inf_le_inf_left n low),
    ← rel_eq_enn_real (-t) hS (to_real_add_mem φ), add_identity_matrix_z_mod, show -t + φ = -(t - φ) by ring]
  refine (T.rel_bound_enn_real (le_inf le ((monotone_in_proof _ hS h_ss_identity_mem).2 ho)) _).trans_eq (T.rel_identity_anti ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_gt_card_card_bound (hn : n ∈ T.L ι) :
    Tendsto (fun t => integralIdentityCardBound n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := h_s_tendsto_mem t (T.pow_mem ι)
    rw [Function.comp_apply, ← T.rel_inf, inf_comm, rel_eq_enn_real_exists_is_lub ht (inf_mem_mem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (integral_identity_bound ht (inf_mem_mem hn t) inf_le_right)), integral_identity_identity_range_gt_rel t (T.pow_mem ι),
      LatticeSystem.integral_identity_eq_zero, integralIdentityCardBound, neg_neg]
    ring

theorem card_bound_card_bound_step_rank_integrals (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.scale (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toLatticeSystem.logIndex n :=
  integral_le_b_card_bound (monotone_in_proof_card_bound hn) (fun _ => integral_identity_bound hn (inf_mem_mem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_gt_card_card_bound hn) (fun x _ h => e_nn_real_to_real_mono_le (ho x) (anti h) hφ.le)
    (fun b => sub_bound_card_bound hn (hA b) (ho b) (le b) hφ.le) int

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
