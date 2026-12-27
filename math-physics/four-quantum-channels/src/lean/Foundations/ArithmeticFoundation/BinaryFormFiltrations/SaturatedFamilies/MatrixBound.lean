-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

private theorem arithmetic_action_to_f (q : ℕ) (x : Fin (q + 1) → M.W) : arithmeticAction M.W (coordImpl K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [arithmetic_action_eq_sum, coordImpl]

private theorem coord_identity_matrix_bound (q : ℕ) : coordImpl K (q + 1) 0 = coordImpl K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coordImpl, trunc, eq_comm]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem add_bound_matrix_bound (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g (q + 1) X ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) + 𝔟.truncInProof g q fun i => X (i + 1) := by
  have lead : (𝔟.supportMemIdeal g (q + 1)).map (coordImpl K (q + 1) 0) = 𝔟.fiber (onePointMatrix g) := by
    rw [coord_identity_matrix_bound, ← Sub.h_identity, 𝔟.trunc_identity hg (by omega), 𝔟.coord_identity hg]
  have sum_mem_submodule_fin_inf := 𝔟.add_identity_trunc hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at sum_mem_submodule_fin_inf
  rw [← sum_mem_submodule_fin_inf, truncInProof, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (coordImpl K (q + 1) 0), truncInProof, inf_assoc]
  refine add_le_add (FiniteMassSubmoduleSystem.strict_mono_rank.monotone ((le_inf_inf_le_left_le _ _ _).trans (inf_le_inf lead.le ?_)))
    (FiniteMassSubmoduleSystem.strict_mono_rank.monotone (inf_le_inf_left _ fun x hx => (iff_equiv_identity _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [arithmetic_action_to_f]
    exact (iff_equiv_identity _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (iff_equiv_identity _ x).1 hx.1 i.succ) i
    exact arithmetic_action_to_f q x ▸ hx.2

theorem sum_bound_matrix_bound (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g q X ≤ ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [value_eq_zero_trunc]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.add_bound_matrix_bound hg q X).trans (add_le_add_right (ih _) _)

theorem mul_identity_eq_matrix_bound : FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)) = 𝔟.rank := by
  simpa [truncInProof, sub_eq_top, 𝔟.mul_identity_pull_eq_fam hg] using (𝔟.arithmetic_action_coord_eq hg fun _ => ⊤).symm

theorem sum_identity_matrix_bound (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.truncInProof g q X = ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [value_eq_zero_trunc]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.add_identity_trunc hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, FiniteMassSubmoduleSystem.rank_bot]
    · simp [truncInProof, h, sub_eq_top, 𝔟.mul_identity_pull_eq_fam hg, 𝔟.mul_identity_eq_matrix_bound hg]

theorem matrix_bound_saturated_families (z : M.F) (q : ℕ) : 𝔟.matrixIntegrableOnLim g z q ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z * q := by
  have const : ∀ (y : M.F) a, (SaturatedFamily.const (𝔟.fiber (onePointMatrix g))).stepIntegrableOnLim g q y a =
      ∑ i : Fin q, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [stepIntegrableOnLim, truncInProof, const_identity _ hg, submodule_system_sub_gt, sum_identity_finite_mass_submodule_system]
  rw [← const_eq_matrix_monotone_le_top_le hg, integrable_eq_step_integrable_on_lim, integrable_eq_step_integrable_on_lim]
  refine integral_mono (integrable_gt_step_integrable_on_lim _ g q z 0) (integrable_gt_step_integrable_on_lim _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.sum_bound_matrix_bound hg q fun i => z.step (a - i))
    (𝔟.sum_identity_matrix_bound hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => L2Filtration.const_eq_top_comp_step (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (L2Filtration.const_eq_bot_comp_step h)

theorem matrix_bound_is_integral_to_subring (z : M.F) : 𝔟.isIntegralToSubring g z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  refine le_of_tendsto (𝔟.tendsto_gt_matrix_tendsto hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.matrix_bound_saturated_families hg z q)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
