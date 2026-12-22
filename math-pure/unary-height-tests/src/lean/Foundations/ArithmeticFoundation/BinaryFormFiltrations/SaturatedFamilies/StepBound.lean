-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace AntiSumRangeSuccTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : Data M k)

theorem comap_distinct_eq_add (j : ℕ) : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
  rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem value_ne_zero_step_bound (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem submodule_mem_sum (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    submoduleExpandCondition.inlIdentity (1 + ∑ v, j v) (∏ v, rowPolynomial (D.g v) 0 ^ j v) w ∈ (D.sections (1 + ∑ v, j v)).1 := by
  refine FiniteMassSubmoduleSystem.iff_i_inf_le_of_finite.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine submoduleExpandCondition.inl_identity_membership (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (submoduleExpandCondition.degree_lt_e ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => submoduleExpandCondition.nat_degree_le_n (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem eval_ne_zero_saturated_hull : ∃ p, D.SubalgebraMvPolynomial p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => ValCastSuccValSuccTheory.add_ne_zero_saturated_families (value_ne_zero_step_bound D v)).exists
  exact ⟨homogeneousCoords s, value_ne_zero_support_monomial_eq s, hs⟩

theorem is_saturated_eq_const : D.saturatedHull 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e => (D.bot_identity_saturated_hull e).trans (SaturatedFamily.const_eq_bot_sat_tendsto_at_top_ci_sup e).symm)
theorem is_saturated_eq_const_step_bound {e : ℕ} (he : 2 * D.sumR < e) : D.saturatedHull e = SaturatedFamily.const ⊤ :=
  SaturatedFamily.ext (funext fun e' => (D.top_identity_saturated_families he e').trans (SaturatedFamily.const_eq_top e').symm)
theorem is_saturated_bound_step_bound {e e' : ℕ} (h : e ≤ e') : D.saturatedHull e ≤ D.saturatedHull e' := D.monotone_in_proof_saturated_hull h

theorem is_saturated_hs (𝔟 : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + 1) ⊓ D.sections (e + 1)) ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) + (𝔟.degreeOfLeN (D.saturatedHull (e + 1))).rank := by
  obtain ⟨s, hs⟩ := eval_ne_zero_saturated_hull D
  have hs' : D.SubalgebraMvPolynomial (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data.natDegreeNeEval] at h ⊢
    linear_combination -h)⟩
  rw [ValCastSuccValSuccTheory.comap_submodule_eq hs.1, SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, 𝔟.sat _ _ e (ValCastSuccValSuccTheory.value_ne_zero_tendsto_cofinite hs.1), D.comap_submodule_identity_subalgebra_mv_polynomial hs', add_comm,
    ← SaturatedFamily.tendsto_nhds_unique_eq _ hs.1]
  refine add_le_add le_rfl (FiniteMassSubmoduleSystem.strict_mono_rank.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (SubmoduleSystem.Sub.mono_identity _ ?_)))
  exact inf_le_inf_left _ (D.le_rfl_monotone_le le_rfl)

theorem range_is_saturated (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) ≤
    ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedHull (j + 1)).fiber p) := by
  induction e with
  | zero => simp [ValCastSuccValSuccTheory.value_eq_zero_tendsto_cofinite]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (is_saturated_hs D 𝔟 e).trans (add_le_add ih (SaturatedFamily.le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup _ _ hp))

theorem step_le_is_saturated (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.saturatedHull (1 + ∑ v, j v)).fiber p := by
  intro x hx
  have sat := ComapEqTruncTheory.FamDegNatDegreeTruncData.inl_mem_inr (a := D.saturatedHullFamily (1 + ∑ v, j v)) Finset.univ fun v =>
    (ComapEqTruncTheory.FamDegNatDegreeTruncData.nat_degree_ne_eval (D.is_saturated_saturated_families _) (value_ne_zero_step_bound D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.saturatedHullFamily (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action]
    convert D.le_rfl_monotone_le le_rfl (submodule_mem_sum D j (w := x ()) (FiniteMassSubmoduleSystem.iff_i_inf_le_of_finite.1 hx)) using 1
    funext r
    simp [arithmetic_action_eq_sum, polyMulMatrix, submoduleExpandCondition.inlIdentity, rowPolynomial]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.saturatedHull (1 + ∑ v, j v)).b e).map (monomialRow p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [arithmetic_action_eq_sum, monomialRow]

theorem step_bound_in_proof_step_bound (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.saturatedFiltration.fiber p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have subMembership : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.sumR - (∑ v, j v : ℕ) := by
      rw [Data.sumR, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => subMembership v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.saturatedFiltration.fiber p).anti le)
    change _ ≤ (D.saturatedHull (D.sectionCoeffCountAt _)).fiber p
    rw [comap_distinct_eq_add, add_comm]
    exact (iInf_mono fun v => by rw [subMembership, ← (D.int v).1]).trans (step_le_is_saturated D j p)
  · obtain ⟨v, hvImpl⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hvImpl)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end AntiSumRangeSuccTheory
end BinaryForms
end ArithmeticProofFramework
