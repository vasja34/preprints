-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CoordLeWithZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralEqZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Isomorphic
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.NormIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}

include hQ in
private theorem submodule_system_sub_mem : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem inf_mem_mem_mem (hx : Q x) (β t : ℝ) : R.subGrpOver x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.submodule_system_sub_mem hQ) (R.T.scale_mem_C _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_in_proof_step_rank_integrals (hx : Q x) (β : ℝ) : Antitone (R.subGrpOver x β) := fun t _ h =>
  le_inf inf_le_left (R.eval_iff_bound_norm_identity hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem sub_condition_range (hx : Q x) (β : ℝ) : R.T.SubConditionClosedSubmoduleSystem (Set.range (R.subGrpOver x β)) (R.mvPolynomialEqLam x β) :=
  (ClosedSubmoduleSystem.range_gt_rel (R.inf_mem_mem_mem hQ hx β) (R.antitone_in_proof_step_rank_integrals hQ hf hp hx β)).1
private theorem at_top_closed_mem (hx : Q x) (β : ℝ) : R.mvPolynomialEqLam x β ∈ R.T.C Unit := (R.sub_condition_range hQ hf hp hx β).1
private theorem at_top_closed_le (hx : Q x) (β t : ℝ) : R.mvPolynomialEqLam x β ≤ R.subGrpOver x β t := (R.sub_condition_range hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem at_top_gt_submodule_system_identity (hx : Q x) (β φ : ℝ) :
    R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (R.subGrpOver x β) fun _ => R.T.subInProof φ (R.mvPolynomialEqLam x β) :=
  (ClosedSubmoduleSystem.range_gt_rel (R.inf_mem_mem_mem hQ hx β) (R.antitone_in_proof_step_rank_integrals hQ hf hp hx β)).2 φ
private theorem norm_identity_antitone_scaling (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.mvPolynomialEqLam x β) φ = φ * gaussianRealReal x.norm β := by
  refine tendsto_nhds_unique
    (ClosedSubmoduleSystem.tendsto_gt_isomorphic (R.at_top_closed_mem hQ hf hp hx β) (R.at_top_closed_le hQ hf hp hx β) (R.at_top_gt_submodule_system_identity hQ hf hp hx β φ))
    (((tendsto_gt_at_top_integral_eq_zero x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [subGrpOver, R.norm_identity_step_rank_integrals hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).eval_iff_eq_norm (Real.exp_pos t),
    Function.comp_apply]
theorem norm_identity_partition_path (hx : Q x) (β : ℝ) :
    R.T.IsPure (R.mvPolynomialEqLam x β) ∧ R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := by
  have rk : R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := (R.norm_identity_antitone_scaling hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.mvPolynomialEqLam x β ≤ R.T.o.pow Unit := (R.at_top_closed_le hQ hf hp hx β 0).trans (inf_le_left.trans (SubmoduleSystem.Sub.n_identity _).ge)
  exact ⟨(ClosedSubmoduleSystem.mul_identity_direct_sum_submodules (R.at_top_closed_mem hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.norm_identity_antitone_scaling hQ hf hp hx β hφ, rk⟩
theorem antitone_in_proof_antitone_scaling (hx : Q x) : Antitone (R.mvPolynomialEqLam x) := fun β β' h => by
  refine (R.sub_condition_range hQ hf hp hx β).2.2 _ (R.at_top_closed_mem hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.at_top_closed_le hQ hf hp hx β' t).trans (inf_le_inf_left _ (ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))

theorem eval_iff_identity_antitone_scaling (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.mvPolynomialEqLam (x.dilate ξ) (ξ * β) = R.mvPolynomialEqLam x β := by
  have e : R.subGrpOver (x.dilate ξ) (ξ * β) = R.subGrpOver x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [subGrpOver, Function.comp_apply, Real.exp_add, Real.exp_log hξ, PartitionPath.eval_iff_identity, mul_assoc]
  rw [mvPolynomialEqLam, mvPolynomialEqLam, e, (add_right_surjective _).range_comp]
theorem aeval_iff_eq_bot_antitone_scaling (β : ℝ) : R.mvPolynomialEqLam PartitionPath.zero β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.norm_identity_partition_path hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).norm_eq_zero_iff.2 rfl, integrable_const_le] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq_of_le_of_local_rank_ge ClosedSubmoduleSystem.is_pure_pow_and_rank.1 pure.2.1 ?_).trans (SubmoduleSystem.Sub.n_identity _)
    rw [ClosedSubmoduleSystem.is_pure_pow_and_rank.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (ClosedSubmoduleSystem.sub_eq_zero_direct_sum_submodules.1.eq_of_le_of_local_rank_ge pure bot_le (rk.trans ClosedSubmoduleSystem.sub_eq_zero_direct_sum_submodules.2.symm).le).symm
theorem range_gt_antitone_scaling (hx : Q x) : R.T.SubSubConditionCondition (Set.range fun β => R.T.scale (-β) (R.mvPolynomialEqLam x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.norm_identity_partition_path hQ hf hp hx β).2
  obtain ⟨n, hn, sup, integralIdentity⟩ := ClosedSubmoduleSystem.range_eq_card (fun β => (R.norm_identity_partition_path hQ hf hp hx β).1)
    (R.antitone_in_proof_antitone_scaling hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_gt_sub_integral_eq_zero _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_eq_zero_step_rank_integrals] at integralIdentity
  obtain ⟨-, -, hScaleAntitoneScaling⟩ := R.integral_identity_identity_coord_le_with_zero hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.mvPolynomialEqLam x β ≤ R.T.scale β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, PartitionPath.eval_iff_eq_x] using (R.at_top_closed_le hQ hf hp hx β 0).trans inf_le_right
    have := (ClosedSubmoduleSystem.monotone_in_proof (-β) (R.at_top_closed_mem hQ hf hp hx β) (R.T.scale_mem_C _ _ hC)).2 h
    rwa [← ClosedSubmoduleSystem.single_eq_mul _ _ hC, neg_add_cancel, ClosedSubmoduleSystem.s_identity hC] at this
  exact ClosedSubmoduleSystem.s_identity_s_membership hn (R.f_membership_mem hx) le (hScaleAntitoneScaling.trans integralIdentity.symm).le ▸ sup
theorem app_eq_move (a : R.T.Action (renamingGroup N)) (ha : ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : renamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.mvPolynomialEqLam x β) = R.mvPolynomialEqLam (x.move g.1) β := by
  have e : ∀ t, a.app g (R.subGrpOver x β t) = R.subGrpOver (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [SubmoduleSystem.Sub.n_identity] at ho
    rw [subGrpOver, a.degree_of_le_n g (R.submodule_system_sub_mem hQ) (R.T.scale_mem_C _ _ (R.mem _ hs)), ho, a.scale g _ _ (R.mem _ hs), ha g _ hs,
      PartitionPath.eval_iff_eq_move, subGrpOver]
  have := a.app_in_proof_closed_submodule_system_action g (Set.forall_mem_range.2 (R.inf_mem_mem_mem hQ hx β)) (R.sub_condition_range hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.subGrpOver x β = _ from funext e] at this
  exact this.isomorphic_impl (R.sub_condition_range hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_gt_submodule_system {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → PartitionPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.subGrpOver (y i) (b i) t) φ) atTop
      (𝓝 (R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (y i) (b i)) φ)) :=
  ClosedSubmoduleSystem.tendsto_gt_isomorphic (ClosedSubmoduleSystem.submodule_system_membership_range_gt_rel v fun i => R.at_top_closed_mem hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => SubmoduleSystem.Sub.scalar_column_image_inclusion _ (R.at_top_closed_le hQ hf hp (hy i) _ t))
    (ClosedSubmoduleSystem.submodule_system_gt_isomorphic v fun i => R.at_top_gt_submodule_system_identity hQ hf hp (hy i) _ φ)

theorem submodule_system_identity_antitone_scaling {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → GaussianRealCondition v → f ⟨v, fun i => (x' (a i)).dilate (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).dilate (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_gt_submodule_system hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_gt_submodule_system hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : infinitePlaceInProof → PartitionPath N) (p : infinitePlaceInProof × Set.Ioi (0 : ℝ)) : PartitionPath N := (x p.1).dilate p.2
  let U (p : (infinitePlaceInProof × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale p.2 (R.U (y x p.1))
  let U' (p : (infinitePlaceInProof × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : infinitePlaceInProof × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = PartitionPath.zero ∧ y x' p₀ = PartitionPath.zero := by simp only [y, p₀, PartitionPath.eval_iff_eq_x, h₀, h₀', and_self]
  have ho := R.submodule_system_sub_mem hQ
  obtain ⟨B, hB⟩ := GenDirectSumSubmodulesMatrixSubCases.eval_identity_tagged_functional_realization.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := GenDirectSumSubmodulesMatrixSubCases.sub_eq_submodule_system_isomorphic.{0} v (fun i => (GenDirectSumSubmodulesMatrixSubCases.gen (p₀, 0)).elimFromRows 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (GenDirectSumSubmodulesMatrixSubCases.integral_identity_identity_sub_eq_app R.T.toLatticeSystem R.T.toLatticeSystem U U' (fun p => ClosedSubmoduleSystem.h_s_tendsto_mem _ (R.f_membership_mem (hy _)))
    (fun p => ClosedSubmoduleSystem.h_s_tendsto_mem _ (R.f_membership_mem (hy' _))) ⟨c, hc.le⟩
    (fun v α hvImpl => R.integral_identity_identity_step_rank_integrals hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β hvImpl => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) hvImpl) hc v hvImpl
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, GenDirectSumSubmodulesMatrixSubCases.eval, MeasuredSubmoduleSystem.rel_identity, U, U', z.1, z.2, R.U_zero, mul_zero, ClosedSubmoduleSystem.s_identity ho,
    SubmoduleSystem.Sub.comap_one, ← ClosedSubmoduleSystem.univ_identity_sup_identity_eq _ ho, mul_left_comm c] at key
  simp only [ClosedSubmoduleSystem.normLeN, subGrpOver]
  rw [key, ENNReal.toReal_mul]
  rfl
end ClosedSubUZeroData

end ArithmeticProofFramework
