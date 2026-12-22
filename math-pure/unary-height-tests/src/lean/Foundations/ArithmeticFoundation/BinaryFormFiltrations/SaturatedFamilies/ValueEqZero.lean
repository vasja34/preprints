-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.StepBound
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}


theorem le_i_inf_sub_le {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (e : ℕ) : d.app _ (D.sections e) ≤ D'.sections e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.app _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (symPowMatrix (D.g v) e).det := (matrix_ne_zero_with_bot_homogenize (D.det v) e).isUnit
  rw [d.sub_submodule_system_eq (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact SubmoduleSystem.Sub.mono_identity _ (le_iInf (α := N.Sub _) fun j =>
    ((d.app _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data
variable (D : Data M k)
theorem step_identity_value_eq_zero (p : K × K) (a : ℝ) : (D.saturatedFiltration.fiber p).step a = (D.saturatedHull (D.sectionCoeffCountAt a)).fiber p := rfl
private theorem step_eq_add_value_eq_zero (p : K × K) (j : ℕ) : (D.saturatedFiltration.fiber p).step (D.sumR - j) = (D.saturatedHull (j + 1)).fiber p := by
  rw [step_identity_value_eq_zero, AntiSumRangeSuccTheory.comap_distinct_eq_add]
theorem step_identity_unused_variables_eq {p : K × K} (hp : D.SubalgebraMvPolynomial p) : D.saturatedFiltration.fiber p = D.ringHomBound p :=
  L2Filtration.ext (funext fun a => by rw [step_identity_value_eq_zero, D.is_saturated_identity_saturated_hull _ hp, D.step_eq_comap_distinct hp])

theorem one_point_infty {p : K × K} (hp : p ≠ 0) : IsIntegerStepWithin (D.saturatedFiltration.fiber p) D.sumR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [step_identity_value_eq_zero, sectionCoeffCountAt, Int.ceil_intCast]
  · have := D.step_eq_add_value_eq_zero p (2 * D.sumR)
    rwa [AntiSumRangeSuccTheory.is_saturated_eq_const_step_bound D (Nat.lt_succ_self _), SaturatedFamily.const_eq_s,
      show (D.sumR - (2 * D.sumR : ℕ) : ℝ) = -D.sumR by push_cast; ring] at this
  · have : D.sectionCoeffCountAt (D.sumR + 1) = 0 := by
      rw [sectionCoeffCountAt, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [step_identity_value_eq_zero, this, AntiSumRangeSuccTheory.is_saturated_eq_const, SaturatedFamily.const_eq_s]
theorem range_identity_value_eq_zero {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) := by
  have botValBotGt : ∀ j, D.matrixZMod (j + 1) = FiniteMassSubmoduleSystem.rank (D.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (D.sections j) := fun _ => rfl
  simp only [step_eq_add_value_eq_zero, SaturatedFamily.tendsto_nhds_unique_eq _ hp, is_saturated_eq_matrix_z_mod, botValBotGt]
  rw [Finset.sum_range_sub fun e => FiniteMassSubmoduleSystem.rank (D.sections e), ValCastSuccValSuccTheory.value_eq_zero_tendsto_cofinite, sub_zero]
theorem sum_identity_value_eq_zero {p : K × K} (hp : p ≠ 0) : (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment := by
  have hermite := D.add_eq_sum_saturated_hull 0
  rw [zero_add, D.range_identity_value_eq_zero hp, ← (D.one_point_infty hp).add_eq_range, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem range_eq_sum {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank (D.sections (e + 1)) =
    (radius (D.saturatedFiltration.fiber p) ^ 2 + (2 * D.sumR + 1) * ∑ v, (D.z v).firstMoment + D.sumR * (D.sumR + 1) * M.mass) / 2 := by
  have first := (D.one_point_infty hp).add_eq_range
  have split : 2 * ∑ j ∈ Finset.range (2 * D.sumR), ((2 * D.sumR : ℕ) - j : ℝ) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) =
      ∑ j ∈ Finset.range (2 * D.sumR), (2 * (D.sumR - j : ℝ) - 1) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) +
        (2 * D.sumR + 1) * ∑ j ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.range_identity_value_eq_zero hp, AntiSumRangeSuccTheory.range_identity_sqrt_bound]
  rw [(D.one_point_infty hp).pow_eq_finrank, ← D.sum_identity_value_eq_zero hp]
  linear_combination split / 2 - (2 * D.sumR + 1) / 2 * first

theorem tendsto_gt_value_eq_zero {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : Tendsto
    (fun e : ℕ => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) - (e - D.sumR) * 𝔟.rank) atTop (𝓝 (D.matrixData 𝔟)) := by
  have matrixNeZero := 𝔟.tendsto_gt_pull_eq_fam D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) fun v => mulEqPrime (D.z v) (D.R v)
  have lim := (matrixNeZero.sub h.tendsto_gt_at_top_tag_kronecker_map).sub_const (D.sumR * 𝔟.rank)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [comap_submodule_identity_saturated_hull, ← Finset.mul_sum, sumR]
    push_cast
    ring
  · simp only [matrixData, SaturatedFamily.matrixLimUnder, sumR, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem le_of_tendsto_tendsto_gt_le {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.matrixData 𝔟 ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) := by
  refine le_of_tendsto (D.tendsto_gt_value_eq_zero h) ((eventually_ge_atTop (2 * D.sumR)).mono fun e he => ?_)
  have cardBoundLabelSpaceGeometry := AntiSumRangeSuccTheory.matrix_eq_range_sqrt_bound (D.one_point_infty hp) (𝔟.fiber p) he
  simp only [step_eq_add_value_eq_zero, 𝔟.tendsto_nhds_unique_eq hp] at cardBoundLabelSpaceGeometry
  linarith [AntiSumRangeSuccTheory.range_is_saturated D 𝔟 hp e]
private theorem matrix_z_mod_identity_value_eq_zero (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) = FiniteMassSubmoduleSystem.rank (D.sections e) - (e - D.sumR) * D.matrixZMod e := by
  have cardBoundLabelSpaceGeometry := AntiSumRangeSuccTheory.matrix_eq_range_sqrt_bound (D.one_point_infty hp) ((D.saturatedHull e).fiber p) (Nat.le_add_left (2 * D.sumR) e)
  have low : ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - j)) =
      FiniteMassSubmoduleSystem.rank (D.sections e) := by
    rw [D.range_identity_value_eq_zero hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.step_eq_add_value_eq_zero p j).trans_le (SaturatedFamily.i_sup_mono_submodule_system_le (AntiSumRangeSuccTheory.is_saturated_bound_step_bound D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (e + j : ℕ)) = (D.saturatedHull e).fiber p := fun j =>
    inf_eq_left.2 ((SaturatedFamily.i_sup_mono_submodule_system_le (AntiSumRangeSuccTheory.is_saturated_bound_step_bound D (by omega)) p).trans_eq (D.step_eq_add_value_eq_zero p _).symm)
  simp only [Finset.sum_range_add, low, high, SaturatedFamily.tendsto_nhds_unique_eq _ hp, is_saturated_eq_matrix_z_mod, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at cardBoundLabelSpaceGeometry
  push_cast at cardBoundLabelSpaceGeometry
  linarith
theorem antisymm_ge_of_tendsto_eq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.matrixData (D.saturatedHull e) = conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) := by
  refine (D.le_of_tendsto_tendsto_gt_le (D.is_saturated_saturated_hull e) hp).antisymm
    (ge_of_tendsto (D.tendsto_gt_value_eq_zero (D.is_saturated_saturated_hull e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) ≤ FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).b (e + j) ⊓ D.sections (e + j)) :=
    FiniteMassSubmoduleSystem.strict_mono_rank.monotone (le_inf (D.lt_or_ge_le_top_le he) (D.fam_le he))
  rw [add_eq_matrix_z_mod] at le
  rw [D.matrix_z_mod_identity_value_eq_zero e hp, is_saturated_eq_matrix_z_mod]
  push_cast
  linarith
theorem add_bound_value_eq_zero {𝔟 limValueEqZero : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) :
    D.matrixData 𝔟 + D.matrixData limValueEqZero ≤ D.matrixData (𝔟.algebraicIndependentAlgebraic limValueEqZero) + D.matrixData (𝔟.degreeOfLeN limValueEqZero) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_gt_value_eq_zero h).add (D.tendsto_gt_value_eq_zero h'))
    ((D.tendsto_gt_value_eq_zero (h.algebraic_independent_algebraic h')).add (D.tendsto_gt_value_eq_zero (h.degree_of_le_n h'))) fun e => ?_
  have c_ne_pow := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := M) (𝔟.b e ⊓ D.sections e) (limValueEqZero.b e ⊓ D.sections e)
  have join : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e ⊔ limValueEqZero.b e ⊓ D.sections e) ≤
      FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.algebraicIndependentAlgebraic limValueEqZero).b e ⊓ D.sections e) := FiniteMassSubmoduleSystem.strict_mono_rank.monotone
    (sup_le (inf_le_inf_right _ (SaturatedFamily.le_sup_left_le_sup_right_le e)) (inf_le_inf_right _ (SaturatedFamily.le_sup_right_le_sat_tendsto_at_top_ci_sup e)))
  have meet : 𝔟.b e ⊓ D.sections e ⊓ (limValueEqZero.b e ⊓ D.sections e) = (𝔟.degreeOfLeN limValueEqZero).b e ⊓ D.sections e := (inf_inf_distrib_right ..).symm
  rw [meet] at c_ne_pow
  linear_combination join - c_ne_pow + (e - D.sumR) * SaturatedFamily.add_identity_sat_tendsto_at_top_ci_sup h h'
theorem fin_le_of_tendsto_of_tendsto_le {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D' : Data N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : D.matrixData 𝔟 ≤ D'.matrixData (𝔟.valueNonnegPolynomialLe d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.tendsto_identity_sat_tendsto_at_top_ci_sup d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_gt_value_eq_zero h) (D'.tendsto_gt_value_eq_zero fin) fun e => ?_
  rw [rk, sumR, sumR, hR, ← d.rank_app]
  refine sub_le_sub_right (FiniteMassSubmoduleSystem.strict_mono_rank.monotone (((d.app _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (ValCastSuccValSuccTheory.fam_bound_directed_e (fun e => d.app (Fin e) (𝔟.b e)) e) (le_i_inf_sub_le d D D' hg hR hz e)
omit [Infinite K] in
private theorem integrable_eq_step_value_eq_zero (c : SaturatedFiltration M) :
    Integrable (fun a => D.matrixData (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.totalDegreeTopCondition c = ∫ a, (D.matrixData (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) := by
  have con := fun v => AntiSumRangeSuccTheory.integrable_gt_step_sqrt_bound c (·.matrixLimUnder (D.g v) (D.z v) (D.R v))
    (by rw [AntiSumRangeSuccTheory.const_eq_matrix (D.det v) (D.int v), L2Filtration.of_lattice_element_bot, matrix_eq_zero_distance_under_scaling])
    ((AntiSumRangeSuccTheory.const_eq_matrix (D.det v) (D.int v) ⊤).trans (L2Filtration.top_identity_deg_identity_top_identity_gt _))
  have dg := AntiSumRangeSuccTheory.integrable_gt_step_sqrt_bound c SaturatedFamily.degree (SaturatedFamily.const_eq_zero _).2 (SaturatedFamily.const_eq_zero _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.matrixData (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) = fun a =>
      ∑ v, ((c.step a).matrixLimUnder (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0) - (c.step a).degree := by
    funext a
    rw [matrixData, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem int_eq_le (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) : D.totalDegreeTopCondition c ≤ conePairing (c.fiber p) (D.saturatedFiltration.fiber p) := by
  obtain ⟨int, eq⟩ := D.integrable_eq_step_value_eq_zero c
  obtain ⟨is_integral_iff, eq'⟩ := AntiSumRangeSuccTheory.integrable_eq_step (c.fiber p) (D.saturatedFiltration.fiber p)
  rw [D.sum_identity_value_eq_zero hp] at is_integral_iff eq'
  rw [eq, eq']
  exact integral_mono int is_integral_iff fun a => sub_le_sub_right (D.le_of_tendsto_tendsto_gt_le (c.deg a) hp) _
theorem finrank_pos (c : SaturatedFiltration M) : D.totalDegreeTopCondition c ≤ c.limUnderCofinite D.saturatedFiltration :=
  ge_of_tendsto' (c.tendsto_gt_matrix_saturated_filtration D.saturatedFiltration) fun s => D.int_eq_le c (value_ne_zero_support_monomial_eq s)
theorem one_point_infty_eq : D.totalDegreeTopCondition D.saturatedFiltration = D.saturatedFiltration.limUnderCofinite D.saturatedFiltration := by
  have hp := value_ne_zero_support_monomial_eq (K := K) OnePoint.infty
  rw [D.saturatedFiltration.pow_identity_lim_under_le_matrix hp, ← matrix_eq_pow, (AntiSumRangeSuccTheory.integrable_eq_step _ _).2, D.sum_identity_value_eq_zero hp, (D.integrable_eq_step_value_eq_zero _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.antisymm_ge_of_tendsto_eq _ hp))
end Data
theorem dist_bound_saturated_families (D D' : Data M k) (hg : D.g = D'.g) : D.saturatedFiltration.matrixStep D'.saturatedFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data M k) (c : SaturatedFiltration M), E.totalDegreeTopCondition c = ∑ v, c.isIntegralToSubring (E.g v) (E.z v) - c.ringHomEqSupport := fun E c => by
    simp only [Data.totalDegreeTopCondition, fun v => SaturatedFiltration.nat_abs_inl_bound_eq (E.det v) c (E.int v)]
  have h₁ := D.finrank_pos D'.saturatedFiltration
  have h₂ := D'.finrank_pos D.saturatedFiltration
  have h₃ := D.one_point_infty_eq
  have h₄ := D'.one_point_infty_eq
  have dist_bound_mul_mem_of_real := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    SaturatedFiltration.sub_le_dist_lim_under_le_matrix (D.det v) D.saturatedFiltration D'.saturatedFiltration (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at dist_bound_mul_mem_of_real
  rw [AntiSumRangeSuccTheory.matrix_identity_eq_sqrt_bound] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact AntiSumRangeSuccTheory.sqrt_bound_saturated_families (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) dist_bound_mul_mem_of_real)
theorem dist_bound_value_eq_zero (D D' : Data M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (dist_bound_saturated_families D D' hg)
  rw [integrable_on_eq_ioi, D.saturatedFiltration.pow_identity_lim_under_le_matrix hp, D'.saturatedFiltration.pow_identity_lim_under_le_matrix hp]
  linarith [D.saturatedFiltration.matrix_bound_lim_under_le_matrix D'.saturatedFiltration hp]
theorem a_identity (D : Data M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (D.saturatedFiltration.fiber p) y := by
  have step : ∀ S, ∑ v, conePairing (L2Filtration.ofLatticeElement S) (D.z v) ≤ conePairing (L2Filtration.ofLatticeElement S) (D.saturatedFiltration.fiber p) := fun S => by
    simpa only [Data.matrixData, fun v => AntiSumRangeSuccTheory.const_eq_matrix (D.det v) (D.int v), (SaturatedFamily.const_eq_zero S).2, sub_zero,
      SaturatedFamily.const_eq_s] using D.le_of_tendsto_tendsto_gt_le (SaturatedFamily.const_eq_zero S).1 hp
  simp only [matrix_identity _ y, L2Filtration.integrable_eq_step y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_gt_step_deg_identity_top_identity_gt _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_gt_step_deg_identity_top_identity_gt _) (y.integrable_gt_step_deg_identity_top_identity_gt _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.sum_identity_value_eq_zero hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem sum_identity_sum_univ_two_eq (D : Data M 2) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 ⊞₂ D.z 1 := by
  refine (L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (fun a b => ?_) (by rw [D.sum_identity_value_eq_zero hp, Fin.sum_univ_two])).symm
  have := AntiSumRangeSuccTheory.step_bound_in_proof_step_bound D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem sum_identity_sum_univ_one_eq (D : Data M 1) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 := by
  refine (L2Filtration.x_eq_y_sq_eq_sq_value_nonneg_le (fun a => ?_) (by rw [D.sum_identity_value_eq_zero hp, Fin.sum_univ_one])).symm
  have := AntiSumRangeSuccTheory.step_bound_in_proof_step_bound D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem value_eq_zero_saturated_families (D : Data M 0) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = 0 := by
  have int : IsIntegerStepWithin (D.saturatedFiltration.fiber p) 0 := D.one_point_infty hp
  refine (L2Filtration.x_eq_y_sq_eq_sq_value_nonneg_le (fun a => ?_) (by simp [D.sum_identity_value_eq_zero hp, L2Filtration.value_eq_zero_matrix_identity])).symm
  rw [L2Filtration.step_eq_bot]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.saturatedFiltration.fiber p).anti (by simpa using ha))
  · exact bot_le

end BinaryForms
end ArithmeticProofFramework
