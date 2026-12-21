-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedFamily
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
variable (𝔟 limValueEqZero : SaturatedFamily M)
theorem sat_add_sub_cancel_right {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b (e + 1)).map (monomialRow p (e + 1))) = FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := by
  rw [ValCastSuccValSuccTheory.comap_submodule_eq hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (ValCastSuccValSuccTheory.value_ne_zero_tendsto_cofinite hp), add_sub_cancel_right]

theorem dep_mem_finsupp_add_monoid_algebra_sign_type {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (monomialRow p e) := ValCastSuccValSuccTheory.dep_mem_finsupp_add_monoid_algebra_sign_type 𝔟.sat.mul hp

private theorem le_i_sup_sub_le (p : K × K) (e : ℕ) : (𝔟.b e).map (monomialRow p e) ≤ 𝔟.fiber p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (monomialRow p e)) e

private theorem tendsto_gt_at_top_saturated_families {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 (FiniteMassSubmoduleSystem.rank (𝔟.fiber p))) := by
  simp only [← 𝔟.sat_add_sub_cancel_right hp]
  exact (CompleteRankLattice.tendsto_gt_at_top_congr (L := M.Sub Unit) (𝔟.dep_mem_finsupp_add_monoid_algebra_sign_type hp)).comp (tendsto_add_atTop_nat 1)

private theorem monotone_gt_add : Monotone fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.sat_add_sub_cancel_right (value_ne_zero_support_monomial_eq OnePoint.infty)]
  exact FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (𝔟.dep_mem_finsupp_add_monoid_algebra_sign_type (value_ne_zero_support_monomial_eq _) (Nat.succ_le_succ h))

theorem tendsto_gt_at_top_sat_tendsto_at_top_ci_sup : Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) :=
  tendsto_atTop_ciSup 𝔟.monotone_gt_add
    ⟨_, Set.forall_mem_range.2 (𝔟.monotone_gt_add.ge_of_tendsto (𝔟.tendsto_gt_at_top_saturated_families (value_ne_zero_support_monomial_eq OnePoint.infty)))⟩

theorem tendsto_nhds_unique_eq {p : K × K} (hp : p ≠ 0) : FiniteMassSubmoduleSystem.rank (𝔟.fiber p) = 𝔟.rank :=
  tendsto_nhds_unique (𝔟.tendsto_gt_at_top_saturated_families hp) 𝔟.tendsto_gt_at_top_sat_tendsto_at_top_ci_sup

theorem matrix_matrix_identity_eq (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.fiber (c • p) = 𝔟.fiber p :=
  iSup_congr fun e => by rw [ValCastSuccValSuccTheory.pow_identity_tendsto_cofinite, SubmoduleSystem.Sub.smul_mem_map_smul_eq (pow_ne_zero _ hc).isUnit]

theorem i_sup_mono_submodule_system_le {𝔟 limValueEqZero : SaturatedFamily M} (h : 𝔟 ≤ limValueEqZero) (p : K × K) : 𝔟.fiber p ≤ limValueEqZero.fiber p :=
  iSup_mono fun e => SubmoduleSystem.Sub.mono_identity _ (iff_iff_const.1 h e)

theorem monotone_gt_mul : Monotone fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.monotone_gt_add.ge_of_tendsto 𝔟.tendsto_gt_at_top_sat_tendsto_at_top_ci_sup e
    push_cast
    linarith

private theorem log_le_pow (e : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * 𝔟.rank := by
  simpa [ValCastSuccValSuccTheory.value_eq_zero_tendsto_cofinite] using 𝔟.monotone_gt_mul e.zero_le

theorem value_nonneg_sat_tendsto_at_top_ci_sup : 0 ≤ 𝔟.degree := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.log_le_pow e)

theorem HasFiniteDegree.tendsto_gt_at_top_tag_kronecker_map {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    Tendsto (fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.degree) := tendsto_atTop_ciSup 𝔟.monotone_gt_mul h

private theorem HasFiniteDegree.adjoin_bound {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e : ℕ) : e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ 𝔟.degree := le_ciSup h e

private theorem c_bound_sat_tendsto_at_top_ci_sup {𝔟 : SaturatedFamily M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ C) :
    𝔟.HasFiniteDegree ∧ 𝔟.degree ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem tendsto_at_top_eq {𝔟 : SaturatedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (𝔟.b e))
    (high : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * ρ) : 𝔟.rank = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) := by
    simpa only [Finset.sum_range_sub fun e => FiniteMassSubmoduleSystem.rank (𝔟.b e), ValCastSuccValSuccTheory.value_eq_zero_tendsto_cofinite, sub_zero] using 𝔟.tendsto_gt_at_top_sat_tendsto_at_top_ci_sup.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have heImpl : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ heImpl, mul_sub, mul_inv_cancel_left₀ heImpl.ne']
    exact low e
  · exact (inv_mul_le_iff₀ heImpl).2 (high e)

theorem const_eq_s (S : M.Sub Unit) (p : K × K) : (const S).fiber p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => ValCastSuccValSuccTheory.univ_sub S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).le_i_sup_sub_le p 1).trans_eq' ?_)
  · rw [hb]
    exact (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le _ S).trans_eq (SubmoduleSystem.Sub.n_identity S)
  · rw [hb, SubmoduleSystem.Sub.pow_eq_obj (s := Matrix.of fun _ _ => 1), SubmoduleSystem.Sub.n_identity]
    ext
    simp [Matrix.mul_apply, monomialRow]

theorem const_identity_sat_tendsto_at_top_ci_sup (S : M.Sub Unit) : (const S).rank = FiniteMassSubmoduleSystem.rank S := by
  rw [← (const S).tendsto_nhds_unique_eq (value_ne_zero_support_monomial_eq OnePoint.infty), const_eq_s]

theorem const_eq_zero (S : M.Sub Unit) : (const S).HasFiniteDegree ∧ (const S).degree = 0 := by
  have h := c_bound_sat_tendsto_at_top_ci_sup (𝔟 := const S) (C := 0) fun e => by
    rw [const_identity_sat_tendsto_at_top_ci_sup, show (const S).b e = piSubspace fun _ => S from rfl, sum_identity_finite_mass_submodule_system]
    simp
  exact ⟨h.1, h.2.antisymm (value_nonneg_sat_tendsto_at_top_ci_sup _)⟩

theorem const_eq_top (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := sub_eq_top
theorem const_eq_bot_sat_tendsto_at_top_ci_sup (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := sub_eq_bot_integral_finset_sum_measure_bot_unique

section
variable [Infinite K] {𝔟 limValueEqZero}

omit [Infinite K] in
private theorem eq_sub_of_add_eq_sat_tendsto_at_top_ci_sup (𝔟 limValueEqZero : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊔ limValueEqZero.b e) =
    FiniteMassSubmoduleSystem.rank (𝔟.b e) + FiniteMassSubmoduleSystem.rank (limValueEqZero.b e) - FiniteMassSubmoduleSystem.rank ((𝔟.degreeOfLeN limValueEqZero).b e) :=
  eq_sub_of_add_eq (FiniteMassSubmoduleSystem.rank_sup_add_rank_inf _ _)

omit [Infinite K] in
private theorem add_sub_cancel_right_submodule_system (𝔟 limValueEqZero : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limValueEqZero.b e).map (monomialRow p e)) ≤ 𝔟.rank + limValueEqZero.rank - FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limValueEqZero.fiber p) := by
  rw [← 𝔟.tendsto_nhds_unique_eq hp, ← limValueEqZero.tendsto_nhds_unique_eq hp, ← FiniteMassSubmoduleSystem.rank_sup_add_rank_inf, add_sub_cancel_right, SubmoduleSystem.Sub.sub_direct_sum_submodules]
  exact FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (sup_le_sup (𝔟.le_i_sup_sub_le p e) (limValueEqZero.le_i_sup_sub_le p e))

theorem le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup (𝔟 limValueEqZero : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.degreeOfLeN limValueEqZero).rank ≤ FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limValueEqZero.fiber p) := by
  rw [← tendsto_nhds_unique_eq _ hp]
  exact FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (le_inf (i_sup_mono_submodule_system_le (iff_iff_const.2 fun _ => inf_le_left) p) (i_sup_mono_submodule_system_le (iff_iff_const.2 fun _ => inf_le_right) p))

private theorem sub_le_sub_left_sat_tendsto_at_top_ci_sup (𝔟 limValueEqZero : SaturatedFamily M) (s : OnePoint K) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limValueEqZero.b e).map (monomialRow (homogeneousCoords s) e)) ≤ 𝔟.rank + limValueEqZero.rank - (𝔟.degreeOfLeN limValueEqZero).rank :=
  (add_sub_cancel_right_submodule_system 𝔟 limValueEqZero (value_ne_zero_support_monomial_eq s) e).trans (sub_le_sub_left (le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup 𝔟 limValueEqZero (value_ne_zero_support_monomial_eq s)) _)

theorem HasFiniteDegree.degree_of_le_n (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) : (𝔟.degreeOfLeN limValueEqZero).HasFiniteDegree :=
  (c_bound_sat_tendsto_at_top_ci_sup (C := 𝔟.degree + limValueEqZero.degree) fun e => by
    have := ValCastSuccValSuccTheory.infinite_one_point (.of_forall fun s => sub_le_sub_left_sat_tendsto_at_top_ci_sup 𝔟 limValueEqZero s e)
    rw [eq_sub_of_add_eq_sat_tendsto_at_top_ci_sup] at this
    linarith [h.adjoin_bound e, h'.adjoin_bound e]).1

theorem gen_bound_sat_tendsto_at_top_ci_sup {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (ρ C : ℝ) (logHeightLeFinrank : ∀ s e, FiniteMassSubmoduleSystem.rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (a e)) :
    (gen a h).HasFiniteDegree ∧ (gen a h).rank = ρ ∧ (gen a h).degree ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteMassSubmoduleSystem.rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank ((gen a h).b e) := fun e => (hlg e).trans (FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (ValCastSuccValSuccTheory.fam_bound_directed_e a e))
  have hrk : (gen a h).rank = ρ := tendsto_at_top_eq low (ValCastSuccValSuccTheory.fam_filter_upwards h logHeightLeFinrank)
  have torsionPoints := c_bound_sat_tendsto_at_top_ci_sup (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨torsionPoints.1, hrk, torsionPoints.2, ValCastSuccValSuccTheory.fam_bound_directed_e a, ValCastSuccValSuccTheory.tendsto_cofinite_saturated_families h logHeightLeFinrank hlg⟩

private theorem add_identity_private (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) :
    (𝔟.algebraicIndependentAlgebraic limValueEqZero).HasFiniteDegree ∧ (𝔟.algebraicIndependentAlgebraic limValueEqZero).rank = 𝔟.rank + limValueEqZero.rank - (𝔟.degreeOfLeN limValueEqZero).rank :=
  (gen_bound_sat_tendsto_at_top_ci_sup (𝔟.sat.mul.submodule_eq_top limValueEqZero.sat.mul) _ (𝔟.degree + limValueEqZero.degree) (sub_le_sub_left_sat_tendsto_at_top_ci_sup 𝔟 limValueEqZero) fun e => by
    rw [eq_sub_of_add_eq_sat_tendsto_at_top_ci_sup]
    linarith [h.adjoin_bound e, h'.adjoin_bound e, (𝔟.degreeOfLeN limValueEqZero).log_le_pow e]).imp_right And.left

theorem HasFiniteDegree.algebraic_independent_algebraic (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limValueEqZero).HasFiniteDegree := (add_identity_private h h').1
theorem add_identity_sat_tendsto_at_top_ci_sup (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limValueEqZero).rank + (𝔟.degreeOfLeN limValueEqZero).rank = 𝔟.rank + limValueEqZero.rank :=
  eq_sub_iff_add_eq.1 (add_identity_private h h').2
theorem le_sup_left_le_sup_right_le : 𝔟 ≤ 𝔟.algebraicIndependentAlgebraic limValueEqZero :=
  iff_iff_const.2 fun e => le_sup_left.trans (ValCastSuccValSuccTheory.fam_bound_directed_e (fun e => 𝔟.b e ⊔ limValueEqZero.b e) e)
theorem le_sup_right_le_sat_tendsto_at_top_ci_sup : limValueEqZero ≤ 𝔟.algebraicIndependentAlgebraic limValueEqZero :=
  iff_iff_const.2 fun e => le_sup_right.trans (ValCastSuccValSuccTheory.fam_bound_directed_e (fun e => 𝔟.b e ⊔ limValueEqZero.b e) e)

theorem drop (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) (T : Finset (OnePoint K)) :
    (𝔟.algebraicIndependentAlgebraic limValueEqZero).degree + (𝔟.degreeOfLeN limValueEqZero).degree + ∑ s ∈ T, (FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limValueEqZero.fiber (homogeneousCoords s)) - (𝔟.degreeOfLeN limValueEqZero).rank)
      ≤ 𝔟.degree + limValueEqZero.degree := by
  obtain ⟨q, hq, zeroLocusNeEval⟩ := ValCastSuccValSuccTheory.card_identity_tendsto_cofinite (M := M) T
  refine le_of_tendsto' (((h.algebraic_independent_algebraic h').tendsto_gt_at_top_tag_kronecker_map.add
    ((h.degree_of_le_n h').tendsto_gt_at_top_tag_kronecker_map.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := zeroLocusNeEval e _ rfl (𝔟.b (e + T.card) ⊔ limValueEqZero.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => add_sub_cancel_right_submodule_system 𝔟 limValueEqZero (value_ne_zero_support_monomial_eq s) (e + T.card)
  have h₃ : FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b (e + T.card) ⊔ limValueEqZero.b (e + T.card)).comap (polyMulMatrix q e (e + T.card))) ≤
      FiniteMassSubmoduleSystem.rank ((𝔟.algebraicIndependentAlgebraic limValueEqZero).b e) := FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (ValCastSuccValSuccTheory.comap_submodule_bound_directed_e (a := fun e => 𝔟.b e ⊔ limValueEqZero.b e) hq rfl)
  have h₄ := h.adjoin_bound (e + T.card)
  have h₅ := h'.adjoin_bound (e + T.card)
  rw [eq_sub_of_add_eq_sat_tendsto_at_top_ci_sup] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (add_identity_private h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_gt_inst_complete_space_sub (h : 𝔟.HasFiniteDegree) (h' : limValueEqZero.HasFiniteDegree) :
    Tendsto (fun s : OnePoint K => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limValueEqZero.fiber (homogeneousCoords s))) cofinite (𝓝 (𝔟.degreeOfLeN limValueEqZero).rank) := by
  have := ValCastSuccValSuccTheory.tendsto_cofinite_tendsto_cofinite (c := 𝔟.degree + limValueEqZero.degree) (fun s => sub_nonneg.2 (le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup 𝔟 limValueEqZero (value_ne_zero_support_monomial_eq s)))
    fun T => by linarith [drop h h' T, (𝔟.algebraicIndependentAlgebraic limValueEqZero).value_nonneg_sat_tendsto_at_top_ci_sup, (𝔟.degreeOfLeN limValueEqZero).value_nonneg_sat_tendsto_at_top_ci_sup]
  simpa using this.add_const (𝔟.degreeOfLeN limValueEqZero).rank
end

theorem tendsto_identity_sat_tendsto_at_top_ci_sup [Infinite K] {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (h : 𝔟.HasFiniteDegree) :
    (𝔟.valueNonnegPolynomialLe d).HasFiniteDegree ∧ (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank ∧ (𝔟.valueNonnegPolynomialLe d).degree ≤ 𝔟.degree ∧
      Tendsto (fun s => RealValuedLattice.rankDistance ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))) cofinite (𝓝 0) := by
  have logHeightLeFinrank : ∀ s e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e) ≤ d.app Unit (𝔟.fiber (homogeneousCoords s)) := fun s e =>
    (d.map_le _ _).trans ((d.app Unit).monotone (𝔟.le_i_sup_sub_le _ e))
  have hgr : ∀ s, FiniteMassSubmoduleSystem.rank (d.app Unit (𝔟.fiber (homogeneousCoords s))) = 𝔟.rank := fun s => by rw [d.rank_app, 𝔟.tendsto_nhds_unique_eq (value_ne_zero_support_monomial_eq s)]
  obtain ⟨fin, hrk, torsionPoints, le, lim⟩ := gen_bound_sat_tendsto_at_top_ci_sup (𝔟.sat.mul.value_nonneg_polynomial_le d) 𝔟.rank 𝔟.degree
    (fun s e => (FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (logHeightLeFinrank s e)).trans_eq (hgr s)) fun e => by rw [d.rank_app]; linarith [h.adjoin_bound e]
  refine ⟨fin, hrk, torsionPoints, squeeze_zero (fun s => RealValuedLattice.rank_distance_nonneg _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.rank).const_mul 2)⟩
  have h₁ := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))
  have h₂ : FiniteMassSubmoduleSystem.rank (M := N) (⨆ e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e)) ≤
      FiniteMassSubmoduleSystem.rank (M := N) ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s) ⊓ d.app Unit (𝔟.fiber (homogeneousCoords s))) :=
    FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (le_inf (iSup_mono fun e => SubmoduleSystem.Sub.mono_identity _ (le e)) (iSup_le (logHeightLeFinrank s)))
  rw [hgr, tendsto_nhds_unique_eq _ (value_ne_zero_support_monomial_eq s), show (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank from hrk] at h₁
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.sub_card_eq]
  linarith
end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
