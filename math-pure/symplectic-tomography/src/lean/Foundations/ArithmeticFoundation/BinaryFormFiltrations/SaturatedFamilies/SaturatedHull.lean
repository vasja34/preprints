-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Data
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.ExistsIdealMvPolynomial
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace Data
variable {k : ℕ} (D : Data M k)

private theorem monotone_gt_step (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem step_identity_saturated_hull (e : ℕ) :
    D.sections e = ⨅ v, DetFinTwoValSuccTheory.existsIdealMvPolynomial (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem mul_eq_sum_saturated_hull : 2 * D.sumR = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem comap_submodule_identity_saturated_hull (e : ℕ) : D.sections e = ⨅ v, (mulEqPrime (D.z v) (D.R v)).comap (matrixFrobenius (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => DetFinTwoValSuccTheory.comap_submodule_identity_det_fin_two_val_succ_theory (D.det v) (D.monotone_gt_step v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem fam_in_proof_saturated_hull : GradedFamily.FamIsSaturatedCondition D.sections := fun α β e => le_iInf fun v =>
  (SubmoduleSystem.Sub.mono_identity _ (iInf_le _ v)).trans (DetFinTwoValSuccTheory.h_identity_matrix_identity (D.det v) (D.monotone_gt_step v) α β e)

theorem comap_submodule_identity_subalgebra_mv_polynomial {α β : K} (h : D.SubalgebraMvPolynomial (β, -α)) (e : ℕ) : (D.sections (e + 1)).comap (linearMulMatrix α β e) = D.sections e := by
  rw [step_identity_saturated_hull, step_identity_saturated_hull, FiniteMassSubmoduleSystem.comap_i_inf_impl]
  exact iInf_congr fun v => DetFinTwoValSuccTheory.comap_submodule_identity_exists_ideal_mv_polynomial (D.det v) (D.monotone_gt_step v)
    (by simpa [natDegreeNeEval, sub_eq_add_neg] using h.2 v) e

private theorem comap_submodule_identity_matrix_z_mod {p : K × K} (hp : D.SubalgebraMvPolynomial p) (e : ℕ) :
    (D.sections (e + 1)).comap (linearMulMatrix p.2 (-p.1) e) = D.sections e := by
  have h := D.comap_submodule_identity_subalgebra_mv_polynomial (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : linearMulMatrix p.2 (-p.1) e = (-1 : K) • linearMulMatrix (-p.2) p.1 e := by
    ext i j
    simp only [linearMulMatrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, SubmoduleSystem.Sub.comap_smul_of_is_unit isUnit_one.neg, h]

private theorem nat_degree_le_mul_saturated_hull : D.vanishingPoly.natDegree ≤ 2 * D.sumR := by
  rw [mul_eq_sum_saturated_hull]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.nat_degree_le_n _ _ _)

private theorem submodule_system_sub_saturated_hull (e : ℕ) : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊥ = ⊥ :=
  submodule_system_sub_hsat_impl (ComapEqTruncTheory.prod_ne_zero _ D.det) e _ D.nat_degree_le_mul_saturated_hull

private theorem submodule_system_sub_saturated_families (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixConstSubSub D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊤ = ⊤ ∧
      SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixConstSubSub D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊥ =
        SubmoduleSystem.Sub.map (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ := by
  rw [mul_eq_sum_saturated_hull]
  exact matrix_in_proof_support_monomial_eq D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) e

private theorem lam_identity_saturated_hull (e : ℕ) : D.sections e = (ComapEqTruncTheory.subConstSubSub (fun v => 2 * D.R v) fun v =>
    mulEqPrime (D.z v) (D.R v)).comap (ComapEqTruncTheory.matrixConstSubSub D.g (fun v => 2 * D.R v) e) := by
  rw [ComapEqTruncTheory.comap_submodule_identity_const_sub_sub, comap_submodule_identity_saturated_hull]

theorem submodule_system_sub_submodule_system (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ ≤ D.sections (e + 2 * D.sumR) := by
  rw [← (D.submodule_system_sub_saturated_families e).2, lam_identity_saturated_hull]
  exact SubmoduleSystem.Sub.monotone_setoid _ bot_le

private theorem comap_submodule_eq_top_saturated_hull (e : ℕ) : (D.sections (e + 2 * D.sumR)).comap (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) = ⊤ :=
  top_unique (SubmoduleSystem.Sub.comap_submodule_iff.1 (D.submodule_system_sub_submodule_system e))

private theorem dep_eq_constant_coeff (p : K × K) (A : M.Sub (Fin 0)) : A.map (monomialRow p 0) = ⊥ := by
  rw [SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees A ⊥, SubmoduleSystem.Sub.sub_eq_bot_submodule_system]

theorem matrix_z_mod_identity_saturated_families {p : K × K} (hp : D.SubalgebraMvPolynomial p) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((D.sections e).map (monomialRow p e)) = D.matrixZMod e := by
  rcases e with _ | e
  · rw [dep_eq_constant_coeff, FiniteMassSubmoduleSystem.rank_bot, matrixZMod, sub_self]
  · rw [matrixZMod, ValCastSuccValSuccTheory.comap_submodule_eq hp.1 (D.sections (e + 1)), D.comap_submodule_identity_matrix_z_mod hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem monotone_gt_saturated_hull {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.sections e).map (monomialRow p e) :=
  ValCastSuccValSuccTheory.dep_mem_finsupp_add_monoid_algebra_sign_type D.fam_in_proof_saturated_hull hp

private theorem add_eq_sum_saturated_families (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections (e + 2 * D.sumR)) = e * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := by
  obtain ⟨g_eq_inl, ker⟩ := D.submodule_system_sub_saturated_families e
  rw [ComapEqTruncTheory.comap_submodule_inf_comm_eq (D.submodule_system_sub_saturated_hull e) ker, comap_submodule_eq_top_saturated_hull, lam_identity_saturated_hull, SubmoduleSystem.Sub.comap_submodule_eq_sub, g_eq_inl,
    top_inf_eq, ComapEqTruncTheory.sum_identity_const_sub_sub, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).add_eq_range, mulEqPrime, sum_identity_finite_mass_submodule_system, Finset.sum_range]

private theorem matrix_z_mod_identity_saturated_hull {e : ℕ} (he : 2 * D.sumR < e) : D.matrixZMod e = M.mass := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.sumR := ⟨e - 1 - 2 * D.sumR, by omega⟩
  rw [matrixZMod, show d + 1 + 2 * D.sumR - 1 = d + 2 * D.sumR by omega, add_eq_sum_saturated_families, add_eq_sum_saturated_families]
  push_cast
  ring

theorem top_identity_saturated_hull {p : K × K} (hp : D.SubalgebraMvPolynomial p) {e : ℕ} (he : 2 * D.sumR < e) : (D.sections e).map (monomialRow p e) = ⊤ :=
  ComapEqTruncTheory.a_eq_b_app_sub le_top ((D.matrix_z_mod_identity_saturated_families hp e).trans (D.matrix_z_mod_identity_saturated_hull he)).ge

theorem add_eq_sum_saturated_hull (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections (e + 2 * D.sumR)) = e * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := D.add_eq_sum_saturated_families e

private theorem antitone_comap_distinct : Antitone D.sectionCoeffCountAt := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem ioc_eq_comap_distinct (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.sectionCoeffCountAt s = D.sectionCoeffCountAt a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [sectionCoeffCountAt, sectionCoeffCountAt, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem mul_lt_comap_distinct : 2 * D.sumR < D.sectionCoeffCountAt (-D.sumR) := by
  rw [sectionCoeffCountAt, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem comap_distinct_eq_zero_saturated_hull : D.sectionCoeffCountAt (D.sumR + 1) = 0 := by
  rw [sectionCoeffCountAt, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem step_gt_saturated_hull (p : K × K) (hp : D.SubalgebraMvPolynomial p) : IsL2Filtration fun a => (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) := by
  refine IsL2Filtration.low_int (fun a b h => D.monotone_gt_saturated_hull hp.1 (D.antitone_comap_distinct h)) (fun a => ?_)
    ⟨_, D.top_identity_saturated_hull hp D.mul_lt_comap_distinct⟩ ⟨D.sumR + 1, by rw [comap_distinct_eq_zero_saturated_hull, dep_eq_constant_coeff]⟩
  obtain ⟨ε, hε, h⟩ := D.ioc_eq_comap_distinct a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def ringHomBound (p : K × K) : M.F := if hp : D.SubalgebraMvPolynomial p then (D.step_gt_saturated_hull p hp).toL2Filtration else 0
theorem step_eq_comap_distinct {p : K × K} (hp : D.SubalgebraMvPolynomial p) (a : ℝ) : (D.ringHomBound p).step a = (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) := by
  simp [ringHomBound, hp]

theorem a_identity_fam_eq (e : ℕ) : D.generatedSections e e = D.sections e := DetFinTwoValSuccTheory.a_identity_is_unit_gt_elim _
theorem fam_le {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.sections e' := DetFinTwoValSuccTheory.atom_bound_nat_degree_x_pow_le D.fam_in_proof_saturated_hull h

private theorem matrix_identity_saturated_hull {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.generatedSections e e').map (monomialRow p e') = (D.sections e).map (monomialRow p e) := DetFinTwoValSuccTheory.exists_eq_add_of_le_le_antisymm_eq hp h

private theorem e_bound_fam_le_le {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.generatedSections e E ≤ D.generatedSections e' E :=
  (DetFinTwoValSuccTheory.e_bound_saturated_families h h').trans (DetFinTwoValSuccTheory.i_sup_mono_le (D.fam_le h) E)

variable [Infinite K]

private theorem eval_ne_zero_saturated_hull {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.SubalgebraMvPolynomial p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.natDegreeNeEval v (homogeneousCoords s) ≠ 0 :=
    eventually_all.2 fun v => ValCastSuccValSuccTheory.add_ne_zero_saturated_families fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (ValCastSuccValSuccTheory.add_ne_zero_saturated_families h)).exists
  exact ⟨homogeneousCoords s, ⟨value_ne_zero_support_monomial_eq s, hs⟩, hl⟩

private theorem exists_imp_saturated_hull : ∃ p, D.SubalgebraMvPolynomial p := (D.eval_ne_zero_saturated_hull (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem add_identity_saturated_hull {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.generatedSections e (e' + 1) ⊓ (D.sections e').map (linearMulMatrix α β e') = (D.generatedSections e e').map (linearMulMatrix α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (SubmoduleSystem.Sub.mono_identity _ (D.fam_le he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.eval_ne_zero_saturated_hull h
    refine DetFinTwoValSuccTheory.add_bound_is_unit_gt_elim (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.fam_in_proof_saturated_hull
      ⟨ValInjValAddNatTheory.nat_degree_le_one_maximal_ideal_membership _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (SubmoduleSystem.Sub.comap · _) (matrix_identity_saturated_families p.2 (-p.1) d).symm).trans (D.comap_submodule_identity_matrix_z_mod hp d)
  · rw [matrix_identity_saturated_families]
    exact DetFinTwoValSuccTheory.e_bound_is_unit_gt_elim he (by have := ComapEqTruncTheory.nat_degree_le_one α β; omega)

private theorem comap_submodule_identity_val_cast_succ_val_succ_theory {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e') ⊓ D.sections e' = D.generatedSections e e' := by
  have := congrArg (SubmoduleSystem.Sub.comap (linearMulMatrix α β e')) (D.add_identity_saturated_hull h he)
  rwa [SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, SubmoduleSystem.Sub.algebra_map_eq_i, SubmoduleSystem.Sub.algebra_map_eq_i, ValCastSuccValSuccTheory.comap_submodule_eq_bot_tendsto_cofinite h, sup_bot_eq, sup_bot_eq] at this

private theorem comap_submodule_identity_private {p : K × K} (hp : D.SubalgebraMvPolynomial p) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix p.2 (-p.1) e') = D.generatedSections e e' := by
  rw [← D.comap_submodule_identity_val_cast_succ_val_succ_theory (ValCastSuccValSuccTheory.value_ne_zero_tendsto_cofinite hp.1) he, left_eq_inf, ← D.comap_submodule_identity_matrix_z_mod hp]
  exact SubmoduleSystem.Sub.monotone_setoid _ (D.fam_le (he.trans e'.le_succ))

theorem add_eq_matrix_z_mod (e j : ℕ) : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) = FiniteMassSubmoduleSystem.rank (D.sections e) + j * D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.exists_imp_saturated_hull
  induction j with
  | zero => simpa using congrArg FiniteMassSubmoduleSystem.rank (D.a_identity_fam_eq e)
  | succ j ih =>
    rw [← add_assoc, ValCastSuccValSuccTheory.comap_submodule_eq hp.1 (D.generatedSections e (e + j + 1)), D.comap_submodule_identity_private hp (Nat.le_add_right e j), ih,
      D.matrix_identity_saturated_hull hp.1 (by omega), D.matrix_z_mod_identity_saturated_families hp]
    push_cast
    ring

private theorem fam_le_le_of_eq_eq {e e' : ℕ} (he : 2 * D.sumR < e) (h : e ≤ e') : D.generatedSections e e' = D.sections e' := by
  refine ComapEqTruncTheory.a_eq_b_app_sub (D.fam_le h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_eq_matrix_z_mod, D.matrix_z_mod_identity_saturated_hull he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.sumR := ⟨e - 2 * D.sumR, by omega⟩
  rw [add_right_comm, add_eq_sum_saturated_hull, add_eq_sum_saturated_hull]
  push_cast
  ring

omit [Infinite K] in
private theorem min_le_add_saturated_hull (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.sumR + 1) ≤ e' + 2 * D.sumR := by omega

theorem is_saturated_saturated_families (e : ℕ) : (D.saturatedHullFamily e).IsSaturated := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees _ _
  have deg := D.nat_degree_le_mul_saturated_hull
  have lin := ComapEqTruncTheory.nat_degree_le_one α β
  have comm : polyMulMatrix D.vanishingPoly (e' + 1) (e' + 2 * D.sumR + 1) * linearMulMatrix α β e' =
      linearMulMatrix α β (e' + 2 * D.sumR) * polyMulMatrix D.vanishingPoly e' (e' + 2 * D.sumR) := by
    rw [matrix_identity_saturated_families, matrix_identity_saturated_families, ComapEqTruncTheory.e_identity_trunc_comap_eq _ (by omega), ComapEqTruncTheory.e_identity_trunc_comap_eq _ (by omega),
      mul_comm D.vanishingPoly]
  rw [saturatedHullFamily, saturatedHullFamily, add_right_comm e' 1, SubmoduleSystem.Sub.comap_eq_v, comm, ← SubmoduleSystem.Sub.comap_eq_v,
    ← D.comap_submodule_identity_val_cast_succ_val_succ_theory h (D.min_le_add_saturated_hull e heImpl), SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, comap_submodule_eq_top_saturated_hull, inf_top_eq]


theorem monotone_in_proof_saturated_hull : Monotone D.saturatedHullFamily := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees _ _).le
  · exact SubmoduleSystem.Sub.monotone_setoid _ (D.e_bound_fam_le_le (min_le_min_right _ h) (D.min_le_add_saturated_hull e₂ heImpl))


theorem bot_identity_saturated_hull (e' : ℕ) : D.saturatedHullFamily 0 e' = ⊥ := by
  have bot : D.generatedSections 0 (e' + 2 * D.sumR) = ⊥ :=
    (congrArg (DetFinTwoValSuccTheory.isUnitGtElim · _) (SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees (D.sections 0) ⊥)).trans (DetFinTwoValSuccTheory.sub_eq_bot_is_unit_gt_elim _ _)
  rw [saturatedHullFamily, Nat.zero_min, bot, submodule_system_sub_saturated_hull]

theorem top_identity_saturated_families {e : ℕ} (he : 2 * D.sumR < e) (e' : ℕ) : D.saturatedHullFamily e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees _ _
  · rw [saturatedHullFamily, D.fam_le_le_of_eq_eq (by omega) (D.min_le_add_saturated_hull e heImpl), comap_submodule_eq_top_saturated_hull]

theorem lt_or_ge_le_top_le {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.saturatedHullFamily e e' := by
  rcases lt_or_ge (2 * D.sumR) e with he | he
  · exact le_top.trans_eq (D.top_identity_saturated_families he e').symm
  · rw [saturatedHullFamily, min_eq_left (he.trans (Nat.le_succ _))]
    exact SubmoduleSystem.Sub.comap_submodule_iff.1 (DetFinTwoValSuccTheory.e_bound_is_unit_gt_elim h (by have := D.nat_degree_le_mul_saturated_hull; omega))

theorem le_rfl_monotone_le {e e' : ℕ} (h : e' ≤ e) : D.sections e' ≤ D.saturatedHullFamily e e' :=
  (D.a_identity_fam_eq e').ge.trans ((D.lt_or_ge_le_top_le le_rfl).trans (D.monotone_in_proof_saturated_hull h e'))

omit [Infinite K] in
private theorem mul_ne_zero_saturated_hull {p : K × K} (hp : D.SubalgebraMvPolynomial p) : ValInjValAddNatTheory.val p (2 * D.sumR) D.vanishingPoly ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), ValInjValAddNatTheory.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ValInjValAddNatTheory.range_identity_with_bot_homogenize]
    | insert v s hvImpl ih =>
      rw [Finset.sum_insert hvImpl, Finset.prod_insert hvImpl, ValInjValAddNatTheory.algebra_map_in_proof_with_bot_homogenize p (ValInjValAddNatTheory.nat_degree_le_n _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.nat_degree_le_n _ _ _)),
        ValInjValAddNatTheory.matrix_matrix_eq_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [mul_eq_sum_saturated_hull]
  exact prod _

omit [Infinite K] in
private theorem eq_or_ne_he_le {p : K × K} (hp : D.SubalgebraMvPolynomial p) (e e' : ℕ) :
    (D.saturatedHullFamily e e').map (monomialRow p e') ≤ (D.sections e).map (monomialRow p e) := by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (dep_eq_constant_coeff p _).trans_le bot_le
  rw [← SubmoduleSystem.Sub.smul_mem_map_smul_eq (D.mul_ne_zero_saturated_hull hp).isUnit, ← DetFinTwoValSuccTheory.mul_eq_eval_is_unit_gt_elim p D.nat_degree_le_mul_saturated_hull rfl,
    ← SubmoduleSystem.Sub.h_identity]
  refine (SubmoduleSystem.Sub.mono_identity _ (SubmoduleSystem.Sub.comap_submodule_le_b _ _)).trans ?_
  rw [D.matrix_identity_saturated_hull hp.1 (D.min_le_add_saturated_hull e heImpl)]
  exact D.monotone_gt_saturated_hull hp.1 (min_le_left _ _)

private theorem antisymm_submodule_system_eq {p : K × K} (hp : D.SubalgebraMvPolynomial p) (e : ℕ) :
    (D.saturatedHullFamily e e).map (monomialRow p e) = (D.sections e).map (monomialRow p e) :=
  (D.eq_or_ne_he_le hp e e).antisymm (SubmoduleSystem.Sub.mono_identity _ (D.le_rfl_monotone_le le_rfl))

def saturatedHull (e : ℕ) : SaturatedFamily M := ⟨D.saturatedHullFamily e, D.is_saturated_saturated_families e⟩

private theorem is_saturated_identity_saturated_families (e : ℕ) {p : K × K} (hp : D.SubalgebraMvPolynomial p) : (D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  le_antisymm (iSup_le (D.eq_or_ne_he_le hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.antisymm_submodule_system_eq hp e).ge)

theorem is_saturated_eq_matrix_z_mod (e : ℕ) : (D.saturatedHull e).rank = D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.exists_imp_saturated_hull
  rw [← SaturatedFamily.tendsto_nhds_unique_eq _ hp.1, D.is_saturated_identity_saturated_families e hp, D.matrix_z_mod_identity_saturated_families hp]

theorem is_saturated_saturated_hull (e : ℕ) : (D.saturatedHull e).HasFiniteDegree := by
  refine ⟨e * D.matrixZMod e - FiniteMassSubmoduleSystem.rank (D.sections e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.saturatedHull e).monotone_gt_mul (Nat.le_add_left j e)).trans ?_
  have low : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) ≤ FiniteMassSubmoduleSystem.rank ((D.saturatedHull e).b (e + j)) :=
    FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (D.lt_or_ge_le_top_le (Nat.le_add_right e j))
  rw [add_eq_matrix_z_mod] at low
  simp only [is_saturated_eq_matrix_z_mod, Nat.cast_add]
  linarith

theorem is_saturated_identity (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.saturatedHull e).fiber p = (D.saturatedHullFamily e e).map (monomialRow p e) := by
  refine (ComapEqTruncTheory.a_eq_b_app_sub (le_iSup (α := M.Sub Unit) (fun e' => ((D.saturatedHull e).b e').map (monomialRow p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exists_imp_saturated_hull
  rw [show (⨆ e', _) = (D.saturatedHull e).fiber p from rfl, SaturatedFamily.tendsto_nhds_unique_eq _ hp, is_saturated_eq_matrix_z_mod, ← D.matrix_z_mod_identity_saturated_families hp', ← D.antisymm_submodule_system_eq hp']
  rcases e with _ | e
  · rw [dep_eq_constant_coeff, dep_eq_constant_coeff]
  · exact ((D.saturatedHull _).sat_add_sub_cancel_right hp'.1 e).trans ((D.saturatedHull _).sat_add_sub_cancel_right hp e).symm

theorem is_saturated_identity_saturated_hull (e : ℕ) {p : K × K} (hp : D.SubalgebraMvPolynomial p) : (D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  D.is_saturated_identity_saturated_families e hp

private theorem comap_submodule_identity_hoff {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.SubalgebraMvPolynomial (onePointMatrix g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.generatedSections e (e' + q)).comap (polyMulMatrix (rowPolynomial g 0 ^ q) e' (e' + q)) = D.generatedSections e e' := by
  induction q with
  | zero => exact (congrArg (SubmoduleSystem.Sub.comap · _) (ComapEqTruncTheory.one_identity_trunc_comap_eq e')).trans (SubmoduleSystem.Sub.comap_one _)
  | succ q ih =>
    have step := D.comap_submodule_identity_private hoff (he.trans (Nat.le_add_right e' q))
    rw [onePointMatrix, neg_neg, matrix_identity_saturated_families] at step
    rw [pow_succ', ← ComapEqTruncTheory.e_identity_trunc_comap_eq _ (e' := e' + q) (by have := ValInjValAddNatTheory.nat_degree_le_n g 0 q; omega),
      ← SubmoduleSystem.Sub.comap_eq_v, ← ih]
    exact congrArg _ step

theorem add_eq_is_saturated {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.SubalgebraMvPolynomial (onePointMatrix g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.generatedSections e (e + j)).map (matrixFrobenius g q _) = (D.saturatedHull e).supportMemIdeal g q := by
  refine ComapEqTruncTheory.a_eq_b_app_sub ?_ (le_of_eq ?_)
  · refine (SubmoduleSystem.Sub.mono_identity _ (D.lt_or_ge_le_top_le (Nat.le_add_right e j))).trans ?_
    rw [ComapEqTruncTheory.comap_submodule_identity_chart hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.saturatedHull e).b n).comap (symPowMatrix g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := ComapEqTruncTheory.comap_submodule_inf_comm_eq (submodule_system_sub_hsat_impl (pow_ne_zero q (ValInjValAddNatTheory.matrix_matrix_ne_zero hg)) (e + i) q
      (ValInjValAddNatTheory.nat_degree_le_n g 0 q)) (DetFinTwoValSuccTheory.comap_submodule_eq_sub_is_unit_gt_elim hg q (e + i)) (D.generatedSections e (e + i + q))
    rw [D.comap_submodule_identity_hoff hoff (Nat.le_add_right e i), add_assoc, add_eq_matrix_z_mod, add_eq_matrix_z_mod, Nat.cast_add] at count
    rw [SaturatedFamily.mul_identity_pull_eq_fam _ hg, is_saturated_eq_matrix_z_mod]
    linarith

theorem is_saturated_bound {e : ℕ} {𝔟 : SaturatedFamily M} (h : D.sections e ≤ 𝔟.b e) : D.saturatedHull e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exists_imp_saturated_hull
  have below : ∀ d ≤ e, D.sections d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.comap_submodule_identity_matrix_z_mod hp, ← 𝔟.sat _ _ d (ValCastSuccValSuccTheory.value_ne_zero_tendsto_cofinite hp.1)]
    exact SubmoduleSystem.Sub.monotone_setoid _ ih) h hd
  refine SaturatedFamily.iff_iff_const.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (SubmoduleSystem.Sub.s_identity_lattice_systems_and_degrees _ _).le
  rw [← (ComapEqTruncTheory.sat_mk_eq_zero 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.sumR) (by rw [mul_eq_sum_saturated_hull])]
  exact SubmoduleSystem.Sub.monotone_setoid _ ((DetFinTwoValSuccTheory.i_sup_mono_le (below _ (min_le_left _ _)) _).trans
    (DetFinTwoValSuccTheory.atom_bound_nat_degree_x_pow_le 𝔟.sat.mul (D.min_le_add_saturated_hull e heImpl)))


theorem submodule_system_saturated_hull {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.saturatedHullFamily e e') ∧ SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.sections e') := by
  have word : ∀ n, SubmoduleSystem.GeneratedBy 𝒰 (Fin n) (D.sections n) := fun n =>
    DetFinTwoValSuccTheory.submodule_system_sub fun v => (DetFinTwoValSuccTheory.submodule_system_sub fun j => (h v _).comap _).map _
  exact ⟨(DetFinTwoValSuccTheory.submodule_system_sub_is_unit_gt_elim fun i => (word _).map _).comap _, word e'⟩

theorem range_gt_is_saturated : (Set.range fun a => D.saturatedHull (D.sectionCoeffCountAt a)).Finite := by
  refine ((Set.finite_Iic (2 * D.sumR + 1)).image D.saturatedHull).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.sectionCoeffCountAt a) (2 * D.sumR + 1), Set.mem_Iic.2 (min_le_right _ _), SaturatedFamily.ext (funext fun e' => ?_)⟩
  simp only [saturatedHull, saturatedHullFamily]
  rw [min_assoc, min_self]
theorem antitone_gt_is_saturated : Antitone fun a => D.saturatedHull (D.sectionCoeffCountAt a) := fun _ _ h => D.monotone_in_proof_saturated_hull (D.antitone_comap_distinct h)
theorem ioc_eq_is_saturated (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.saturatedHull (D.sectionCoeffCountAt s) = D.saturatedHull (D.sectionCoeffCountAt a) :=
  (D.ioc_eq_comap_distinct a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem is_saturated_eq_const_saturated_families : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊤ :=
  ⟨-D.sumR, SaturatedFamily.ext (funext fun e => (D.top_identity_saturated_families D.mul_lt_comap_distinct e).trans (SaturatedFamily.const_eq_top e).symm)⟩
theorem is_saturated_eq_const_saturated_hull : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊥ :=
  ⟨D.sumR + 1, SaturatedFamily.ext (funext fun e => (D.comap_distinct_eq_zero_saturated_hull ▸ D.bot_identity_saturated_hull e).trans (SaturatedFamily.const_eq_bot_sat_tendsto_at_top_ci_sup e).symm)⟩
def saturatedFiltration : SaturatedFiltration M :=
  ⟨fun a => D.saturatedHull (D.sectionCoeffCountAt a), D.range_gt_is_saturated, fun _ => D.is_saturated_saturated_hull _, D.antitone_gt_is_saturated, D.ioc_eq_is_saturated, D.is_saturated_eq_const_saturated_families, D.is_saturated_eq_const_saturated_hull⟩
abbrev h (D : Data M k) (hOneIdentitySaturatedHull : M.mass = 1) : SaturatedFiltration M := D.saturatedFiltration
end Data
end BinaryForms
end ArithmeticProofFramework
