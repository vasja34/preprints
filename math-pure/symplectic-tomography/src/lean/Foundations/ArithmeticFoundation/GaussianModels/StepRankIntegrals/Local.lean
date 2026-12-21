-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MassRep
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.InrBoundEqStep
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

structure LocalImpl (ℓ : ℕ) where
  R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)
  act : R.T.Action (renamingGroup MixedAlphabetIndex)
  hActEqMove : ∀ (g : renamingGroup MixedAlphabetIndex) x, x.IsFinitelySupportedFiltration → act.app g (R.U x) = R.U (x.move g.1)
  specializationData : SpecializationData Z.M R.T
  hGrpOverIdentitySubmoduleSystemIdentity : ∀ x b, x.IsFinitelySupportedFiltration → specializationData.specialize ((Z.F x).step b) = R.mvPolynomialEqLam x b

theorem range_identity_local : Set.range (subRepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration Z.F) = subStepRankIntegrals PartitionPath.IsFinitelySupportedFiltration Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem power_series_eq_mv_polynomial {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.LocalImpl ℓ) := by
  have hf := Z.model.let_ib_gt hℓ
  obtain ⟨R⟩ := u_zero aeval_iff_imp_map Z.model hf
  obtain ⟨a, ha⟩ := R.sub_eq_app aeval_iff_imp_map hf.b_gt
  have hp := Z.hx_model hℓ R
  obtain ⟨b, hb⟩ := exists_atom_map_f Z.M Z.rep.mass R.T (subRepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration Z.F) (fun p => R.mvPolynomialEqLam p.1.1 p.2)
    (fun ι _ => by rw [Z.range_identity_local]; exact Z.gen ι)
    (fun p => (R.norm_identity_partition_path aeval_iff_imp_map hf.b_gt hp p.1.2 p.2).1)
    ⟨(⟨_, aeval_iff_imp_map.zero⟩, 0), by
      change (Z.F PartitionPath.zero).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.aeval_iff_eq_bot_antitone_scaling aeval_iff_imp_map hf.b_gt hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.inr_bound_eq_step hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace LocalImpl
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ
theorem subgroup_equiv_prod : D.R.T.SubmoduleSystemSubCondition ℓ := D.R.subgroup_equiv_prod hℓ aeval_iff_imp_map Z.model
theorem action_on_specialization (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.specializationData.specialize S) = D.specializationData.specialize ((Z.massRep.act.hom g).app ι S) := by
  refine D.specializationData.action_on_specialization Z.rep.mass Z.massRep.act Z.massRep.rank_act D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.massRep.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.massRep.act_step_eq_step_move g x b hx
  refine Eq.trans ?_ (congrArg D.specializationData.specialize e).symm
  rw [D.hGrpOverIdentitySubmoduleSystemIdentity x b hx, D.hGrpOverIdentitySubmoduleSystemIdentity _ b (hx.move g.2)]
  exact D.R.app_eq_move aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R) D.act D.hActEqMove g hx b
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
