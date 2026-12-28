module

public import PathFactorization.Diagonal
import ArithmeticFoundation.GaussianModels.CentralLimitModels.TendstoGtAtTop
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MemLpStrongDual

/-! A centered finite-variance fixed point of the normalized two-copy law is Gaussian.
The dyadic weights meet the small-weight condition in the foundation's limit theorem. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework MeasureTheory Filter Topology Finset
open scoped NNReal Classical
open IsProbabilityMeasureMemLpTheory

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

def Stable (μ : Measure (ℝ × ℝ)) : Prop :=
  μ = (μ ∗ μ).map (fun z => (halfRoot : ℝ) • z)

theorem stable_step (h : Stable μ) (L : StrongDual ℝ (ℝ × ℝ)) (t : ℝ) :
    charFun (μ.map L) t = charFun (μ.map L) (halfRoot * t) ^ 2 := by
  unfold Stable at h
  nth_rw 1 [h]
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  simp only [Function.comp_def, map_smul, smul_eq_mul]
  rw [charFun_map_mul_comp L.continuous.aemeasurable,
    charFun_map_eq_charFunDual_smul, charFun_map_eq_charFunDual_smul,
    charFunDual_conv, sq]

theorem dyadic_char (h : Stable μ) (L : StrongDual ℝ (ℝ × ℝ)) (n : ℕ) :
    (∏ _c ∈ Finset.range (2 ^ n), charFun (μ.map L) ((halfRoot : ℝ) ^ n)) =
      charFunDual μ L := by
  rw [Finset.prod_const, Finset.card_range]
  induction n with
  | zero => simp [charFunDual_eq_charFun_map_one]
  | succ n ih =>
    rw [← ih, pow_succ' (halfRoot : ℝ), pow_succ' (2 : ℕ), pow_mul,
      ← stable_step h L]

theorem dyadic_limit (h : Stable μ) (h₂ : MemLp id 2 μ) (h₀ : ∫ z, z ∂μ = 0)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual μ L = Complex.exp (-(↑(∫ z, L z ^ 2 ∂μ) / 2)) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hi : Integrable (fun z : ℝ × ℝ => z) μ := h₂.integrable one_le_two
  have hL₂ : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL).2
      (mem_lp_in_proof_central_limit_models h₂ L)
  have hL₀ : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), L.integral_comp_comm hi, h₀, map_zero]
  have ho := char_fun_eq_pow (μ.map L) hL₂ hL₀
  rw [integral_map hL (by fun_prop)] at ho
  have hs (n : ℕ) : ∑ _c ∈ Finset.range (2 ^ n), ((halfRoot : ℝ) ^ n) ^ 2 = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, ← pow_mul, mul_comm n 2, pow_mul,
      half_root_sq, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hh : 0 < (halfRoot : ℝ) := half_root_pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hh.le
    (show (halfRoot : ℝ) < 1 by nlinarith [half_root_sq])
  have hw : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _c ∈ Finset.range (2 ^ n),
      |(halfRoot : ℝ) ^ n| ≤ ε := fun ε hε =>
    (ht.eventually (gt_mem_nhds hε)).mono fun n hn _ _ =>
      (abs_of_pos (pow_pos hh n)).trans_le hn.le
  have hlim := tendsto_gt_at_top_tendsto_gt_at_top_central_limit_models
    (s := fun n => Finset.range (2 ^ n)) (w := fun n _ => (halfRoot : ℝ) ^ n)
    hs hw norm_charFun_le_one (integral_nonneg fun z => sq_nonneg (L z)) ho
  simp_rw [dyadic_char h L] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

theorem gaussian_of_stable (h : Stable μ) (h₂ : MemLp id 2 μ) (h₀ : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, μ = ArithmeticProofFramework.measureTaggedFunctionalRealization p q r := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := pow_identity_mem_lp_strong_dual fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq
      (integral_identity_mem_lp_strong_dual h₂ s t)
  refine ⟨p, q, r, ?_⟩
  change μ = IsProbabilityMeasureMemLpTheory.measureTaggedFunctionalRealization p q r
  apply Measure.ext_of_charFunDual
  funext L
  have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
    rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2)
      (aeval_identity_mem_lp_strong_dual L z)), integral_identity_mem_lp_strong_dual h₂,
      ← hp, ← hq, ← hr]
    ring
  rw [char_fun_dual_eq_cexp, hQ, dyadic_limit h h₂ h₀]

end PathFactorization
