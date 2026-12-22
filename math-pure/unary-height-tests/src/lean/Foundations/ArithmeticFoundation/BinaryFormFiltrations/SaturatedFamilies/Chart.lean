-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)

theorem iff_and_self {N : FiniteMassSubmoduleSystem.{0} K} {𝔞 : SaturatedFamily N} {𝔟 : SaturatedFamily M} (h : ∀ e, rank (𝔞.b e) = rank (𝔟.b e)) :
    𝔞.rank = 𝔟.rank ∧ (𝔞.HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ 𝔞.degree = 𝔟.degree := by
  simp only [SaturatedFamily.HasFiniteDegree, SaturatedFamily.degree, SaturatedFamily.rank, h, and_self]

theorem tendsto_gt_at_top_chart (q : ℕ) : Tendsto (fun e => rank (𝔟.b (e + q)) - rank (𝔟.b e)) atTop (𝓝 (q * 𝔟.rank)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_gt_at_top_sat_tendsto_at_top_ci_sup.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.rank]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def evalEqZeroChart (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotone_gt_trunc (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [power_series_identity_trunc_comap_eq q e, ← trunc_identity_nat_degree (e' := e + 1) (by simp), ← SubmoduleSystem.Sub.h_identity]
    exact mono_identity _ (eq_zero_or_pos_subsingleton_le 𝔟.sat.mul fun j hj => by simp; omega)

theorem le_i_sup_of_le_nat_degree_le (p : K[X]) (e q : ℕ) : (𝔟.b e).map (polyMulMatrix p e q) ≤ evalEqZeroChart 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_identity_nat_degree le_rfl q, ← SubmoduleSystem.Sub.h_identity]
  exact mono_identity _ (eq_zero_or_pos_subsingleton_le 𝔟.sat.mul fun j hj => by omega)

theorem mul_identity_chart (q : ℕ) : rank (evalEqZeroChart 𝔟 q) = q * 𝔟.rank := by
  have h := (CompleteRankLattice.tendsto_gt_at_top_congr (L := M.Sub (Fin q)) (monotone_gt_trunc 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_gt_at_top_chart 𝔟 q)
  rw [comap_submodule_inf_comm_eq (comap_submodule_eq_bot_trunc_comap_eq q e) (comap_submodule_eq_sub_trunc_comap_eq q e) (𝔟.b (e + q)),
    (FamDegNatDegreeTruncData.polynomial_mv_polynomial_trunc_comap_eq 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem trunc_identity_chart {q q' : ℕ} (h : q ≤ q') : (evalEqZeroChart 𝔟 q').map (trunc K q q') = evalEqZeroChart 𝔟 q := by
  simp only [evalEqZeroChart, submodule_system_eq_sub, SubmoduleSystem.Sub.h_identity, trunc_identity_saturated_families h]

theorem pow_bound_in_proof_chart (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (evalEqZeroChart 𝔟 q).map (polyMulMatrix (r * X ^ i) q n) ≤ evalEqZeroChart 𝔟 n := by
  simp only [evalEqZeroChart, submodule_system_eq_sub, SubmoduleSystem.Sub.h_identity, trunc_eq_pow r hn]
  exact iSup_le fun e => le_i_sup_of_le_nat_degree_le 𝔟 _ e n

theorem pow_bound_le_refl_le (r : K[X]) (q : ℕ) : (evalEqZeroChart 𝔟 q).map (polyMulMatrix r q q) ≤ evalEqZeroChart 𝔟 q := by
  simpa using pow_bound_in_proof_chart 𝔟 r (i := 0) (le_refl q)

theorem comap_submodule_identity_comap_eq_trunc_theory (q i : ℕ) : (evalEqZeroChart 𝔟 (q + i)).comap (polyMulMatrix (X ^ i) q (q + i)) = evalEqZeroChart 𝔟 q := by
  refine (a_eq_b_app_sub (comap_submodule_iff.1 ?_) ?_).symm
  · simpa using pow_bound_in_proof_chart 𝔟 1 (le_refl (q + i))
  · have h := comap_submodule_inf_comm_eq (comap_submodule_eq_bot_trunc_comap_eq i q) (comap_submodule_eq_sub_trunc_comap_eq i q) (evalEqZeroChart 𝔟 (q + i))
    rw [trunc_identity_chart 𝔟 (Nat.le_add_left i q), mul_identity_chart, mul_identity_chart, Nat.cast_add] at h
    rw [mul_identity_chart]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrix_identity_chart (e : ℕ) : (symPowMatrix g e)⁻¹ = symPowMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← matrix_identity_with_bot_homogenize, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_one_with_bot_homogenize])

theorem comap_submodule_eq_matrix {e : ℕ} (A : M.Sub (Fin e)) : A.comap (symPowMatrix g e) = A.map (symPowMatrix g⁻¹ e) := by
  rw [comap_submodule_identity_app_sub (matrix_ne_zero_with_bot_homogenize hg e), matrix_identity_chart hg]

theorem fam_gt_comap_submodule_chart : GradedFamily.IsSaturated fun e => (𝔟.b e).comap (symPowMatrix g e) := by
  simp only [comap_submodule_eq_matrix hg]
  simpa using 𝔟.sat.algebra_map_saturated_family (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def chartImpl : SaturatedFamily M := ⟨_, fam_gt_comap_submodule_chart 𝔟 hg⟩

theorem elim_identity_chart (q : ℕ) : 𝔟.supportMemIdeal g q = evalEqZeroChart (chartImpl 𝔟 hg) q := rfl

theorem chart_identity_chart : (chartImpl 𝔟 hg).rank = 𝔟.rank :=
  (iff_and_self fun e => (sub_inf_bot_eq (comap_submodule_eq_bot_app_sub (matrix_ne_zero_with_bot_homogenize hg e)) _).symm.trans
    (congrArg rank (comap_submodule_eq_a_app_sub (matrix_ne_zero_with_bot_homogenize hg e) _))).1

theorem mul_identity_pull_eq_fam (q : ℕ) : rank (𝔟.supportMemIdeal g q) = q * 𝔟.rank := by rw [elim_identity_chart 𝔟 hg, mul_identity_chart, chart_identity_chart]

theorem comap_submodule_identity_chart (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixFrobenius g q e) = (A.comap (symPowMatrix g e)).map (trunc K q e) := by
  rw [comap_submodule_identity_app_sub (matrix_ne_zero_with_bot_homogenize hg e), SubmoduleSystem.Sub.h_identity, matrixFrobenius]

omit hg in
theorem matrix_eq_det_chart (e : ℕ) : monomialRow (onePointMatrix g) e * symPowMatrix g e = g.det ^ (e - 1) • (coordImpl K 1 0 * trunc K 1 e) := by
  rw [matrix_identity_submodule_system]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [monomialRow, onePointMatrix, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coordImpl, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem coord_identity : (𝔟.supportMemIdeal g 1).map (coordImpl K 1 0) = 𝔟.fiber (onePointMatrix g) := by
  rw [SaturatedFamily.supportMemIdeal, submodule_system_eq_sub]
  refine iSup_congr fun e => ?_
  rw [SubmoduleSystem.Sub.h_identity, ← smul_mem_map_smul_eq (hg.isUnit.pow (e - 1)), ← matrix_eq_det_chart, ← SubmoduleSystem.Sub.h_identity,
    comap_submodule_eq_a_app_sub (matrix_ne_zero_with_bot_homogenize hg e)]

omit hg in
theorem trunc_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (piSubspace fun _ => S).map t ≤ piSubspace fun _ => S := by
  have h : ∀ n, (piSubspace fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    a_eq_b fun x => (iff_equiv_identity _ x).trans aeval_mem_submodule_fix_sub.symm
  rw [h, h]
  exact arithmetic_action_sum_mem_le t S

theorem const_identity (S : M.Sub Unit) (q : ℕ) : (SaturatedFamily.const S).supportMemIdeal g q = piSubspace fun _ => S := by
  refine a_eq_b_app_sub (iSup_le fun e => ?_) ?_
  · rw [← comap_submodule_identity_chart hg]
    exact trunc_le _ S
  · simp [sum_identity_finite_mass_submodule_system, mul_identity_pull_eq_fam _ hg, SaturatedFamily.const_identity_sat_tendsto_at_top_ci_sup]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
