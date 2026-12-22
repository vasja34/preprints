-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GaussianGeometry
import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowEqMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

theorem differential_eq_aeval_aeval : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := L2Filtration.pow_eq_matrix_central_limit_models (L := Z.M.Sub Unit) h
  have norm : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → radius (Z.F y) ^ 2 = PartitionPath.entropyProfilePairing I y y := fun hy => by
    rw [(Z.rep.add_eq_range aeval_iff_imp_map Z.model ⟨I, hy⟩).2, hy.norm_eq_valuation_bound]
  rw [conePairing, Z.rep.dist_eq_valuation_bound aeval_iff_imp_map Z.model hx hx' hc, PartitionPath.valuation_bound_identity_partition_path hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact law_linear_combination_eq (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem exists_subalgebra_algebraic_independent {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((Z.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → PartitionPath MixedAlphabetIndex := fun o => o.elim (fun _ => .zero) x
  have on : ∀ o j, (X o j).IsFiltrationOn (c.I j) := fun o j => by
    cases o
    exacts [PartitionPath.aeval_iff_elim_inr, h _ j]
  rw [← FiniteMassSubmoduleSystem.submodule_system_identity_general_position, ← FiniteMassSubmoduleSystem.submodule_system_identity_general_position]
  refine Z.rep.submodule_system_sub_sub_eq_app aeval_iff_imp_map Z.model (fun o => PartitionPath.listSum (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.of_fn_in_proof (on o)).2) (fun o => (c.of_fn_in_proof (on o)).1)
    ⟨none, c.aeval_iff_identity_block_copies.2, c.aeval_iff_identity_block_copies.1⟩ (fun o => ?_)
    (fun w s β hw => Z.powerInvariant_J c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.of_fn_in_proof (on o)).2.norm_eq_zero_iff, ← (c.of_fn_in_proof (on o)).1.norm_eq_zero_iff, c.norm_eq_of_fn (on o)]

def massRep : GaussianGeometry ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.sub_eq_app aeval_iff_imp_map Z.model Z.gen).choose
  rank_act := (Z.rep.sub_eq_app aeval_iff_imp_map Z.model Z.gen).choose_spec.1
  act_step_eq_step_move g x a h := (Z.rep.sub_eq_app aeval_iff_imp_map Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.differential_eq_aeval_aeval
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.eval_iff_eq_scale_roots aeval_iff_imp_map Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.exists_subalgebra_algebraic_independent

end PowerInvariantGaussianModel

end ArithmeticProofFramework
