-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework

theorem L2Filtration.add_identity_inf_mem_term {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) :
    (y ⊔ y').firstMoment + (y ⊓ y').firstMoment = y.firstMoment + y'.firstMoment := by
  simp only [L2Filtration.step_identity_step_gt]
  rw [← integral_add (L2Filtration.integrable_gt_step_step_gt _) (L2Filtration.integrable_gt_step_step_gt _),
    ← integral_add (L2Filtration.integrable_gt_step_step_gt _) (L2Filtration.integrable_gt_step_step_gt _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [L2Filtration.step_identity_l2_filtration, L2Filtration.step_identity_comp_step]
  linarith [RealValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a)]

theorem L2Filtration.step_identity_eq_inf_mem_term {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [L2Filtration.step_identity_l2_filtration, L2Filtration.step_identity_comp_step, L2Filtration.step_eq_bot]
  split_ifs <;> simp

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem SubSubConditionCondition.isomorphic_impl {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) (h' : T.SubSubConditionCondition s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem add_identity_lattice_system (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toLatticeSystem.logIndex (S ⊔ S') + T.toLatticeSystem.logIndex (S ⊓ S') = T.toLatticeSystem.logIndex S + T.toLatticeSystem.logIndex S' :=
  LatticeSystem.add_identity_lattice_system ⟨S, hS⟩ ⟨S', hS'⟩
end ClosedSubmoduleSystem

namespace SpecializationData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : SpecializationData M T)

def RangeStepConditionInfMemTerm (y : M.F) (n : T.Sub Unit) : Prop := T.SubSubConditionCondition (Set.range fun β => T.scale (-β) (b.specialize (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem mv_polynomial_ne_is_homogeneous (S : M.Sub Unit) : b.specialize S ∈ T.C Unit := (b.pure S).1.1

theorem RangeStepConditionInfMemTerm.le (h : b.RangeStepConditionInfMemTerm y n) (β : ℝ) : T.scale (-β) (b.specialize (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem RangeStepConditionInfMemTerm.step_le_n (h : b.RangeStepConditionInfMemTerm y n) : b.specialize (y.step 0) ≤ n := by
  simpa only [neg_zero, ClosedSubmoduleSystem.s_identity (mv_polynomial_ne_is_homogeneous _)] using h.le 0

theorem RangeStepConditionInfMemTerm.mono (h : b.RangeStepConditionInfMemTerm y n) (h' : b.RangeStepConditionInfMemTerm y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((ClosedSubmoduleSystem.monotone_in_proof _ (mv_polynomial_ne_is_homogeneous _) (mv_polynomial_ne_is_homogeneous _)).2 (b.specialize.mono (le β))).trans (h'.le β)

theorem RangeStepConditionInfMemTerm.nat_abs_in_proof (h : b.RangeStepConditionInfMemTerm y n) (c : ℝ) : b.RangeStepConditionInfMemTerm (y.shift c) (T.scale (-c) n) := by
  have term : ∀ β, T.scale (-(β + c)) (b.specialize ((y.shift c).step (β + c))) =
      T.scale (-c) (T.scale (-β) (b.specialize (y.step β))) := fun β => by
    rw [L2Filtration.nat_abs_eq_step, add_sub_cancel_right, ← ClosedSubmoduleSystem.single_eq_mul _ _ (mv_polynomial_ne_is_homogeneous _), neg_add, add_comm]
  refine ⟨T.scale_mem_C _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (ClosedSubmoduleSystem.monotone_in_proof _ (T.scale_mem_C _ _ (mv_polynomial_ne_is_homogeneous _)) h.1).2 (h.le β)
  · have back : B = T.scale (-c) (T.scale c B) := by rw [← ClosedSubmoduleSystem.single_eq_mul _ _ hB, neg_add_cancel, ClosedSubmoduleSystem.s_identity hB]
    have hCBoundInfMemTerm := T.scale_mem_C c B hB
    rw [back, ClosedSubmoduleSystem.monotone_in_proof _ h.1 hCBoundInfMemTerm]
    refine h.2.2 _ hCBoundInfMemTerm (Set.forall_mem_range.2 fun    β => ?_)
    rw [← ClosedSubmoduleSystem.monotone_in_proof (-c) (T.scale_mem_C _ _ (mv_polynomial_ne_is_homogeneous    _)) hCBoundInfMemTerm, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.mass = 1)
include hm

theorem step_in_proof_inf_mem_term : b.RangeStepConditionInfMemTerm 0 T.o := by
  have ho : T.o ∈ T.C Unit := SubmoduleSystem.Sub.n_identity T.o ▸ ClosedSubmoduleSystem.h_ss_identity_mem
  have top : b.specialize (⊤ : M.Sub Unit) = T.o := (b.realize_top hm).trans (SubmoduleSystem.Sub.n_identity _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [L2Filtration.step_eq_bot]
    split_ifs with hβ
    · rw [top]
      exact T.scale_le _ (neg_nonneg.2 hβ) _ ho
    · rw [b.sub_eq_bot, ClosedSubmoduleSystem.sub_eq_bot_range_gt_rel]
      exact bot_le
  · simpa only [L2Filtration.step_eq_bot, le_refl, ite_true, top, neg_zero, ClosedSubmoduleSystem.s_identity ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem exists_mass_sub (y : M.F) : ∃ n ∈ T.L Unit, b.RangeStepConditionInfMemTerm y n ∧ T.toLatticeSystem.logIndex n = y.firstMoment := by
  have mass : totalRank (M.Sub Unit) = 1 := hm
  have e : (fun β => T.localRank (b.specialize (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then ArithmeticProofFramework.totalRank (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FiniteMassSubmoduleSystem.sub_card_eq]
  rw [L2Filtration.step_identity_step_gt, ← e]
  exact ClosedSubmoduleSystem.range_eq_card (fun β => (b.pure _).1) (fun _ _ le => b.specialize.mono (y.anti le))
    (e ▸ L2Filtration.integrable_gt_step_step_gt y)

theorem RangeStepConditionInfMemTerm.z_mod_iff (h : b.RangeStepConditionInfMemTerm y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.exists_mass_sub hm y
  ClosedSubmoduleSystem.SubSubConditionCondition.isomorphic_impl h' h ▸ mem

theorem RangeStepConditionInfMemTerm.integral_identity (h : b.RangeStepConditionInfMemTerm y n) : T.toLatticeSystem.logIndex n = y.firstMoment :=
  let ⟨_, _, h', integralIdentity⟩ := b.exists_mass_sub hm y
  ClosedSubmoduleSystem.SubSubConditionCondition.isomorphic_impl h' h ▸ integralIdentity

theorem RangeStepConditionInfMemTerm.step_le_antisymm (h : b.RangeStepConditionInfMemTerm y n) : b.RangeStepConditionInfMemTerm (y ⊔ 0) (n ⊔ T.o) := by
  have zero := step_in_proof_inf_mem_term (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.exists_mass_sub hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [L2Filtration.step_eq_bot] at term
  rw [L2Filtration.step_identity_l2_filtration, L2Filtration.step_eq_bot]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem RangeStepConditionInfMemTerm.integral_identity_identity_inf_mem_term (h : b.RangeStepConditionInfMemTerm y n) : T.toLatticeSystem.logIndex (n ⊓ T.o) = (y ⊓ 0).firstMoment := by
  have zero := step_in_proof_inf_mem_term (b := b) hm
  have e := ClosedSubmoduleSystem.add_identity_lattice_system (h.z_mod_iff hm) (zero.z_mod_iff hm)
  rw [(h.step_le_antisymm hm).integral_identity hm, h.integral_identity hm, zero.integral_identity hm] at e
  linarith [L2Filtration.add_identity_inf_mem_term y 0]

theorem RangeStepConditionInfMemTerm.degree_of_le_n (h : b.RangeStepConditionInfMemTerm y n) (h' : b.RangeStepConditionInfMemTerm y' n') (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) :
    b.RangeStepConditionInfMemTerm (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', integralIdentity⟩ := b.exists_mass_sub hm (y ⊓ y')
  refine ClosedSubmoduleSystem.s_identity_s_membership mem ((T.L _).inf_mem (h.z_mod_iff hm) (h'.z_mod_iff hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have c_ne_pow := ClosedSubmoduleSystem.add_identity_lattice_system (h.z_mod_iff hm) (h'.z_mod_iff hm)
  rw [h.integral_identity hm, h'.integral_identity hm] at c_ne_pow
  linarith [L2Filtration.add_identity_inf_mem_term y y']

theorem RangeStepConditionInfMemTerm.step_bound_in_proof_inf_mem_term (h : b.RangeStepConditionInfMemTerm y n) (h' : b.RangeStepConditionInfMemTerm y' n')
    (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) : b.specialize (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (step_in_proof_inf_mem_term (b := b) hm).z_mod_iff hm
  have hn := (T.L _).inf_mem (h.z_mod_iff hm) ho
  have hn' := (T.L _).inf_mem (h'.z_mod_iff hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.exists_mass_sub hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine ClosedSubmoduleSystem.s_identity_s_membership ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have c_ne_pow := ClosedSubmoduleSystem.add_identity_lattice_system hn hn'
    have hAddIdentityIdentityInfMemTerm := L2Filtration.add_identity_inf_mem_term (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.integral_identity_identity_inf_mem_term hm, h'.integral_identity_identity_inf_mem_term hm, (h.degree_of_le_n hm h' e).integral_identity_identity_inf_mem_term hm] at c_ne_pow
    rw [← inf_inf_distrib_right, ← L2Filtration.step_identity_eq_inf_mem_term] at hAddIdentityIdentityInfMemTerm
    rw [hN.integral_identity_identity_inf_mem_term hm]
    linarith
  rw [eq]
  exact le_inf hN.step_le_n ((b.pure _).1.2.1.trans (SubmoduleSystem.Sub.n_identity _).le)
end SpecializationData

end ArithmeticProofFramework
