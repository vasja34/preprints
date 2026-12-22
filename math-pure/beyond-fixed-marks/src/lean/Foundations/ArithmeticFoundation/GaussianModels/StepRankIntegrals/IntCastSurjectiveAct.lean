-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ResidueData
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.DepSubalgebraEndDegreeDepData
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.FiltrationStepCardinality
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace SpecializationData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : SpecializationData M T) {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def polynomialIdentity : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.specialize

private theorem z_mod_iff (S : M.Sub ι) : b.specialize S ∈ T.C ι := (b.pure S).1.1
private theorem above_bound (S : M.Sub ι) : b.specialize S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem polynomial_identity_identity_int_cast_surjective_act (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S) = FiniteMassSubmoduleSystem.rank S :=
  (r.hMemIntCastSurjectiveAct _ (b.z_mod_iff S) (b.above_bound S)).trans (b.pure S).2

private theorem reduce_direct_sum (S : M.Sub ι) (S' : M.Sub κ) :
    b.polynomialIdentity r (S.directSum S' : M.Sub (ι ⊕ κ)) = (b.polynomialIdentity r S).directSum (b.polynomialIdentity r S') :=
  (congrArg r.ρ (b.specialize_direct_sum S S')).trans (r.hBBoundIntCastSurjectiveAct _ (b.z_mod_iff S) (b.above_bound S) _ (b.z_mod_iff S') (b.above_bound S'))

private theorem polynomial_identity_bound (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.polynomialIdentity r S).map (intMatrixCast K t) ≤ b.polynomialIdentity r (S.map (intMatrixCast ℚ t)) ∧
    r.M.rel (b.polynomialIdentity r (S.map (intMatrixCast ℚ t))) ((b.polynomialIdentity r S).map (intMatrixCast K t)) ≤
      T.rel (b.specialize (S.map (intMatrixCast ℚ t))) ((b.specialize S).map t) := by
  have e : (b.polynomialIdentity r S).map (intMatrixCast K t) = r.ρ ((b.specialize S).map t) := (r.matrixIntCastSurjectiveAct t _ (b.z_mod_iff S) (b.above_bound S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel_identity_dep_subalgebra_end_degree_dep_data (b.z_mod_iff _) (b.above_bound _) (T.map_mem_C t _ (b.z_mod_iff S)) ((b.map t S).trans (b.above_bound _))).trans_le
    (T.rel_bound _ le_sup_left)

private theorem polynomial_identity_identity_step_rank_integrals {S S' : M.Sub ι} (h : b.specialize (S ⊔ S') = b.specialize S ⊔ b.specialize S') :
    FiniteMassSubmoduleSystem.rank (b.polynomialIdentity r S ⊓ b.polynomialIdentity r S') = FiniteMassSubmoduleSystem.rank (S ⊓ S') := by
  have sup : b.polynomialIdentity r (S ⊔ S') = b.polynomialIdentity r S ⊔ b.polynomialIdentity r S' :=
    (congrArg r.ρ h).trans (r.hMemStepRankIntegrals _ (b.z_mod_iff S) (b.above_bound S) _ (b.z_mod_iff S') (b.above_bound S'))
  have mod := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (b.polynomialIdentity r S) (b.polynomialIdentity r S')
  rw [← sup, b.polynomial_identity_identity_int_cast_surjective_act, b.polynomial_identity_identity_int_cast_surjective_act, b.polynomial_identity_identity_int_cast_surjective_act] at mod
  linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S']

private theorem submodule_system_sub_int_cast_surjective_act (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := r.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun j => intMatrixCast K v j i) (b.polynomialIdentity r (U i))) =
      T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => b.specialize (U i)) := by
  have mem := ClosedSubmoduleSystem.submodule_system_membership_range_gt_rel v fun i => b.z_mod_iff (U i)
  have le : (SubmoduleSystem.Sub.isUnitGtElim v fun i => b.specialize (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.above_bound _)
  rw [← r.hMemIntCastSurjectiveAct _ mem le, r.submodule_system_identity_dep_subalgebra_end_degree_dep_data v fun i => ⟨b.z_mod_iff _, b.above_bound _⟩, FiniteMassSubmoduleSystem.submodule_system_identity_general_position]
  rfl
end SpecializationData

namespace PowerInvariantGaussianModel.LocalImpl
variable {Z : PowerInvariantGaussianModel} {P : ℕ} [hP : Fact P.Prime] (D : Z.LocalImpl P) (r : D.R.T.DepSubalgebraEndDegreeDepData (ZMod P))

private theorem act_in_proof_int_cast_surjective_act {a : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.specializationData.polynomialIdentity r S) = D.specializationData.polynomialIdentity r ((Z.massRep.act.hom g).app Unit S)) :
    Z.massRep.SubSubgroupEquivTopPairData r.M (D.specializationData.polynomialIdentity r) a where
  logLeNatAbs := D.specializationData.polynomial_identity_identity_int_cast_surjective_act r
  top := (congrArg r.ρ (D.specializationData.realize_top Z.rep.mass)).trans r.top_identity_dep_subalgebra_end_degree_dep_data
  act := ha
  pair _ _ hx hx' β β' := D.specializationData.polynomial_identity_identity_step_rank_integrals r (D.step_identity_submodule_system_identity hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, intMatrixCast (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.specializationData.submodule_system_sub_int_cast_surjective_act r w _).trans (Eq.trans ?_ (D.specializationData.submodule_system_sub_int_cast_surjective_act r w _).symm)
    have pow := fun i => D.hGrpOverIdentitySubmoduleSystemIdentity _ (β i) (c.of_fn_in_proof (hx i)).1
    have sum := fun i => D.hGrpOverIdentitySubmoduleSystemIdentity _ (β i) (c.of_fn_in_proof (hx i)).2
    exact (congrArg (fun V => D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim w V)) (funext pow)).trans
      ((D.submodule_system_identity_step_rank_integrals hP.out c w x β hx).trans (congrArg (fun V => D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim w V)) (funext sum)).symm)

theorem nonempty_residue_data_zmod : Nonempty (ResidueData Z.massRep D.specializationData (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.z_mod_dep_subalgebra_end_degree_dep_data P (D.subgroup_equiv_prod hP.out)
  obtain ⟨a, hZModIntCastSurjective, hZModIntCastSurjectiveIntCastSurjectiveAct⟩ := r.sub_eq_app ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.specializationData.polynomialIdentity r S) = D.specializationData.polynomialIdentity r ((Z.massRep.act.hom g).app ι S) := fun g ι _ S =>
    (hZModIntCastSurjectiveIntCastSurjectiveAct g ι _ (D.specializationData.z_mod_iff S) (D.specializationData.above_bound S)).trans (congrArg r.ρ (D.action_on_specialization hP.out g S))
  exact ⟨{ res := (D.act_in_proof_int_cast_surjective_act r (a := ⟨a, hZModIntCastSurjective⟩) fun g => act g Unit).cardIdentity
           red := D.specializationData.polynomialIdentity r
           rank_reduction := D.specializationData.polynomial_identity_identity_int_cast_surjective_act r
           reduce_step _ _ _ := rfl
           reduce_action g ι _ S := (act g ι S).symm
           reduce_direct_sum := D.specializationData.reduce_direct_sum r
           polynomial_identity_bound := D.specializationData.polynomial_identity_bound r }⟩
end PowerInvariantGaussianModel.LocalImpl

end ArithmeticProofFramework
