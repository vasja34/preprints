-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def cellInProof (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem mul_iff_ceil_low (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ cellInProof δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [cellInProof, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem monotone_in_proof_ceil_low (hδ : 0 < δ) : Monotone (cellInProof δ θ R) := fun a b h => by
  unfold cellInProof
  gcongr

theorem r_bound_ceil_low (a : ℝ) : |cellInProof δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [cellInProof]
  exact_mod_cast this

theorem monotone_r_bound (hδ : 0 < δ) : L2Filtration.PrimesPminLogPminData (cellInProof δ θ R) :=
  ⟨monotone_in_proof_ceil_low hδ, R, fun a => (r_bound_ceil_low a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem neg_le_neg_monotone_gt (hδ : 0 < δ) : L2Filtration.PrimesPminLogPminData fun a => -cellInProof δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (monotone_in_proof_ceil_low hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (r_bound_ceil_low _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem monotone_r_bound_eq_z_identity {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    L2Filtration.comp (cellInProof δ θ R) (monotone_r_bound hδ) n = roundedTruncation R ((δ⁻¹ • n).shift θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ cellInProof δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ cellInProof δ θ R b := fun b => by
    rw [cellInProof, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [L2Filtration.comp_step, roundedTruncation, L2Filtration.inl_bound_eq_step, L2Filtration.step_identity, L2Filtration.nat_abs_eq_step, L2Filtration.step_bound_in_proof ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, mul_iff_ceil_low hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem step_cut (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (L2Filtration.comp _ (neg_le_neg_monotone_gt (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -cellInProof δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -cellInProof δ θ R (-b) ↔ ¬ m ≤ cellInProof δ θ R (-b) := by
      rw [cellInProof]
      norm_cast
      omega
    rw [lt, mul_iff_ceil_low hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [L2Filtration.comp_step, Set.mem_ofPred_eq, cut]

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
