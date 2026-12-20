-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Local
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InfMemTerm
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.BotLtStep
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Isomorphic
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace PowerInvariantGaussianModel

private theorem star_identity_eq_nat_abs (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    Z.J (FilteredColumnSystem.starIdentity x β x' β') = ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  have units : GaussianRealCondition (FilteredColumnSystem.starIdentity x β x' β').v := (FilteredColumnSystem.star_identity_is_admissible hx hx' β β').2
  rw [← Z.rep.deg _ (FilteredColumnSystem.star_identity_is_admissible hx hx' β β'), dite_eq_left_of_fintype_gt, step_identity_eq_bot_lt_step Z.rep.mass units]
  refine congrArg _ (L2Filtration.ext (funext fun b => ?_))
  rw [step_identity_step_rank_integrals, submodule_system_identity_gaussian_real_sub, SubmoduleSystem.Sub.scalar_column_image_identity_s_membership]
  exact congrArg₂ _ (SubmoduleSystem.Sub.submodule_system_eq_u _) (SubmoduleSystem.Sub.submodule_system_eq_u _)

namespace LocalImpl
variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ

private theorem model_in_proof_submodule_system_identity {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : D.specializationData.RangeStepConditionInfMemTerm (Z.F x) (D.R.U x) := by
  simpa only [SpecializationData.RangeStepConditionInfMemTerm, D.hGrpOverIdentitySubmoduleSystemIdentity x _ hx] using
    D.R.range_gt_antitone_scaling aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R) hx

private theorem integral_identity_eq_nat_abs {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    D.R.T.toLatticeSystem.logIndex (D.R.T.scale (-β) (D.R.U x) ⊔ D.R.T.scale (-β') (D.R.U x')) =
      ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  rw [← Z.star_identity_eq_nat_abs hx hx', Z.model.columnFunctionalAxioms.star_identity_eq_add hx hx', ← Z.with_lp_identity hℓ D.R hx hx',
    ← (Z.model.let_ib_gt hℓ).b_gt.star_identity_eq_add hx hx', ← D.R.value _ (FilteredColumnSystem.star_identity_is_admissible hx hx' β β'), SubmoduleSystem.Sub.scalar_column_image_identity_s_membership]
  exact congrArg _ (congrArg₂ _ (SubmoduleSystem.Sub.submodule_system_eq_u _).symm (SubmoduleSystem.Sub.submodule_system_eq_u _).symm)

private theorem step_bound_in_proof_submodule_system_identity {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' t : ℝ) :
    D.specializationData.specialize ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.subGrpOver x b t ⊔ D.R.subGrpOver x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFinitelySupportedFiltration → (y.dilate (Real.exp t)).IsFinitelySupportedFiltration := fun hy => aeval_iff_imp_map.scale hy pos
  have step : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFinitelySupportedFiltration → ∀ a,
      ((Z.F (y.dilate (Real.exp t))).shift (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.dilate (Real.exp t)) = _ := Z.rep.eval_iff_eq_scale_roots aeval_iff_imp_map Z.model hy ne
    rw [L2Filtration.nat_abs_eq_step, scale, L2Filtration.step_bound_in_proof ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.model_in_proof_submodule_system_identity hℓ (plus hx)).nat_abs_in_proof (-(Real.exp t * b))).step_bound_in_proof_inf_mem_term Z.rep.mass
    ((D.model_in_proof_submodule_system_identity hℓ (plus hx')).nat_abs_in_proof (-(Real.exp t * b'))) (D.integral_identity_eq_nat_abs hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem at_top_gt_submodule_system_identity {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (b φ : ℝ) :
    D.R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (D.R.subGrpOver x b) fun _ => D.R.T.subInProof φ (D.R.mvPolynomialEqLam x b) := by
  refine (ClosedSubmoduleSystem.range_gt_rel (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.scale_mem_C _ _ (D.R.mem _ ?_)))
    (D.R.antitone_in_proof_step_rank_integrals aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ aeval_iff_imp_map.zero
  · exact aeval_iff_imp_map.scale hx (Real.exp_pos t)

theorem step_identity_submodule_system_identity {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' : ℝ) :
    D.specializationData.specialize ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.specializationData.specialize ((Z.F x).step b) ⊔ D.specializationData.specialize ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.specializationData.specialize S ∈ D.R.T.C Unit := fun S => (D.specializationData.pure S).1.1
  refine le_antisymm (ClosedSubmoduleSystem.s_bound (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.specializationData.specialize.mono.le_map_sup _ _)
  rw [D.hGrpOverIdentitySubmoduleSystemIdentity x b hx, D.hGrpOverIdentitySubmoduleSystemIdentity x' b' hx', ClosedSubmoduleSystem.subInProof, sup_sup_distrib_right]
  exact D.R.T.toCompleteMeasuredSubmoduleSystem.e_real_le_deg (((D.at_top_gt_submodule_system_identity hℓ hx b φ).submodule_eq_top (D.at_top_gt_submodule_system_identity hℓ hx' b' φ)).mono
    (.of_forall (D.step_bound_in_proof_submodule_system_identity hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem submodule_system_identity_step_rank_integrals {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (c.pow (x i)) (a i)) =
      D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (PartitionPath.listSum (List.ofFn (x i))) (a i)) := by
  have key := D.R.submodule_system_identity_antitone_scaling aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R)
    (infinitePlaceInProof := {y : Fin m → PartitionPath MixedAlphabetIndex // ∀ j, (y j).IsFiltrationOn (c.I j)}) (fun y => PartitionPath.listSum (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.of_fn_in_proof y.2).2) (fun y => (c.of_fn_in_proof y.2).1)
    ⟨⟨fun _ => PartitionPath.zero, fun _ => PartitionPath.aeval_iff_elim_inr⟩, c.aeval_iff_identity_block_copies.2, c.aeval_iff_identity_block_copies.1⟩ 1 one_pos
    (fun v y ξ β hξ hvImpl => by
      simpa only [one_mul, (c.eval_iff_identity_partition_path (hξ _) _).1, (c.eval_iff_identity_partition_path (hξ _) _).2] using
        Z.powerInvariant_prime ℓ hℓ c v (fun i j => ((y i).1 j).dilate (ξ i)) β hvImpl fun i j => ((y i).2 j).dilate_of_pos (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
