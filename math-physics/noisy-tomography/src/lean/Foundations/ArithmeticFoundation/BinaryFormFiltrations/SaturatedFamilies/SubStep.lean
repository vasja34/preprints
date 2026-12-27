-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.FixSub
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.CeilLow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure TopIntSmulSubData (M : FiniteMassSubmoduleSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  top_in_proof : L2Filtration.IsOpposite z z'
  int : IsIntegerStepWithin z R
namespace TopIntSmulSubData
variable (c : TopIntSmulSubData M)
theorem is_integral_iff : IsIntegerStepWithin c.z' c.R := LeISupIdemTheory.ceil_int_cast_anti c.top_in_proof c.int
theorem value_eq_zero_prod_mk_left_hn (n : ℕ) : L2Filtration.IsOpposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.top_in_proof.smul n
def smul (n : ℕ) : TopIntSmulSubData M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.value_eq_zero_prod_mk_left_hn n, c.int.smul n⟩
def subSubStep (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ piSubspace fun _ => c.z.step m) ⊔ piSubspace fun _ => c.z.step (m + 1)) ⊓ piSubspace fun _ => c.z'.step (-m)
private theorem top_int_sub_step : LeISupIdemTheory.SubalgebraEndTopIntIdemData c.z c.z' c.R (LeISupIdemTheory.exists_idem_eval_distinct c.top_in_proof c.int).choose :=
  (LeISupIdemTheory.exists_idem_eval_distinct c.top_in_proof c.int).choose_spec
theorem monotone_in_proof_sub_step (ι : Type) [Fintype ι] : Monotone (c.subSubStep ι) := LeISupIdemTheory.monotone_sub
theorem top_int_matrix_eq (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (c.subSubStep ι S) = FiniteMassSubmoduleSystem.rank S := c.top_int_sub_step.int_le_rfl_eq S
theorem top_identity_sub_step (ι : Type) [Fintype ι] : c.subSubStep ι ⊤ = ⊤ := c.top_int_sub_step.top_eq_finrank_identity
theorem bot_identity_sub_step (ι : Type) [Fintype ι] : c.subSubStep ι ⊥ = ⊥ := c.top_int_sub_step.sub_eq_bot_lipschitz_with
theorem top_int_matrix_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.subSubStep ι A).map t ≤ c.subSubStep κ (A.map t) := c.top_int_sub_step.fix_le t A
theorem comap_submodule_bound_sub_step {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.subSubStep ι (B.comap t) ≤ (c.subSubStep κ B).comap t := c.top_int_sub_step.comap_submodule_bound_fix_sub t B
theorem direct_sum_submodules_identity_sub_step {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.subSubStep (ι ⊕ κ) (A.directSum B) = (c.subSubStep ι A).directSum (c.subSubStep κ B) := c.top_int_sub_step.direct_sum_submodules_identity_fix_sub A B
def valueNonnegPolynomialLe : FiniteMassSubmoduleSystem.LaxHom M M where
  app ι _ := ⟨c.subSubStep ι, c.monotone_in_proof_sub_step ι⟩
  rank_app ι _ := c.top_int_matrix_eq ι
  app_top ι _ := c.top_identity_sub_step ι
  map_le := c.top_int_matrix_le
  le_comap := c.comap_submodule_bound_sub_step
  app_directSum := c.direct_sum_submodules_identity_sub_step
theorem top_int_sub (S : M.Sub Unit) : L2Filtration.PairingsCancelAt c.z c.z' (c.subSubStep Unit S) := c.top_int_sub_step.iff_sub_fix_sub S
theorem s_identity_sub_step {S : M.Sub Unit} (h : L2Filtration.PairingsCancelAt c.z c.z' S) : c.subSubStep Unit S = S := c.top_int_sub_step.s_identity_fix_sub h
theorem law_eq (x : M.F) : conePairing (c.valueNonnegPolynomialLe.mapFiltration x) c.z = conePairing x c.z := by
  have law : L2Filtration.jointRankMeasure (c.valueNonnegPolynomialLe.mapFiltration x) c.z = L2Filtration.jointRankMeasure x c.z := L2Filtration.measure_identity _ _ fun a b =>
    (L2Filtration.joint_rank_measure_ici_prod_ici x c.z a b).trans (c.top_int_sub_step.step_u_identity (x.step a) b).symm
  rw [L2Filtration.low_identity, L2Filtration.low_identity, law]
end TopIntSmulSubData

theorem TopIntSmulSubData.icc_iff (c : TopIntSmulSubData M) : ∃ π : ℤ → M.toSubmoduleSystem.subalgebraEnd, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, SubmoduleSystem.Sub.subRealValuedLattice (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, SubmoduleSystem.Sub.subRealValuedLattice (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, SubmoduleSystem.Sub.subRealValuedLattice (π i) ⊤) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt c.z c.z' S ↔ ∀ m, S.subRealValuedLattice (π m) ≤ S :=
  have h := c.top_int_sub_step
  ⟨LeISupIdemTheory.oneLeValuation _, h.mul_identity_one_le_valuation, fun _ _ => h.mul_eq_zero_one_le_valuation, h.icc_eq_one, h.top_eq_step_one_le_valuation, h.step_eq_sub_saturated_families, h.step_eq_sub_one_le_valuation,
    h.s_eq_step_shift_is_compl⟩
theorem step_identity_sub_step {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : TopIntSmulSubData M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      (∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := LeISupIdemTheory.monotone_r_bound_eq_z_identity (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (LeISupIdemTheory.monotone_r_bound pos) (LeISupIdemTheory.neg_le_neg_monotone_gt pos), eq ▸ range_step_identity R _⟩, rfl, eq,
    fun _ => h.shift_const _ (LeISupIdemTheory.monotone_r_bound pos) (LeISupIdemTheory.neg_le_neg_monotone_gt pos), fun _ => LeISupIdemTheory.step_cut pos n'⟩
theorem cell_iff {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : TopIntSmulSubData M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      ∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S :=
  (step_identity_sub_step h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end BinaryForms
namespace ResidueGeometry
export BinaryForms (TopIntSmulSubData)
end ResidueGeometry
end ArithmeticProofFramework
