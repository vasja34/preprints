-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SubUZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.UZeroMem
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ScalarSubmoduleMaps

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

theorem u_zero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : Nonempty (ClosedSubUZeroData Q f) :=
  (hf.aevalIffMonotone hQ h).local_resolution_data_ne_zero_sub_eq_app.map BGtIsAdmissibleSubData.uZeroMem

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q)
theorem f_membership_mem {x : PartitionPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ClosedSubmoduleSystem.s_identity (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem integral_identity_identity_partition_path {x : PartitionPath N} (hx : Q x) (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-ϑ) (R.U x)) = ϑ := by
  have := R.value (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => ϑ) (FilteredColumnSystem.is_admissible_in_proof (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [FilteredColumnSystem.identitySystem, SubmoduleSystem.Sub.matrix_eq_u] using this
private theorem integral_identity_eq_nat_abs {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) = f (FilteredColumnSystem.starIdentity x β x' β') := by
  rw [← R.value _ (FilteredColumnSystem.star_identity_is_admissible hx hx' β β'), SubmoduleSystem.Sub.scalar_column_image_identity_s_membership]
  exact congrArg _ (congrArg₂ _ (SubmoduleSystem.Sub.submodule_system_eq_u _).symm (SubmoduleSystem.Sub.submodule_system_eq_u _).symm)
theorem rel_eq_enn_real_enn_real {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have := R.integral_identity_eq_nat_abs hx hx' 0 ϑ
  rw [neg_zero, ClosedSubmoduleSystem.s_identity (R.mem x hx)] at this
  rw [ClosedSubmoduleSystem.rel_identity_unit_translation (R.f_membership_mem hx) (ClosedSubmoduleSystem.h_s_tendsto_mem _ (R.f_membership_mem hx')), this, R.integral_identity_identity_partition_path hx' hf]
  rfl
private theorem rel_eq_sub_coord_le_with_zero {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (r : ℝ) :
    RealValuedLattice.rel (⟨_, R.f_membership_mem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.f_membership_mem hx'⟩) = f (FilteredColumnSystem.twoColumnTest x x' r) - r := by
  have e : (ShiftLattice.shift r ⟨_, R.f_membership_mem hx'⟩ : R.T.L Unit) = ⟨_, ClosedSubmoduleSystem.h_s_tendsto_mem (-r) (R.f_membership_mem hx')⟩ :=
    Subtype.ext ((R.T.scale_eq_shift_neg (-r) ⟨_, R.f_membership_mem hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := RealValuedLattice.val_sup_add_val_inf (⟨_, R.f_membership_mem hx⟩ : R.T.L Unit) ⟨_, ClosedSubmoduleSystem.h_s_tendsto_mem (-r) (R.f_membership_mem hx')⟩
  rw [← R.rel_eq_enn_real_enn_real hx hx' hf, ClosedSubmoduleSystem.rel_identity_unit_translation (R.f_membership_mem hx) (ClosedSubmoduleSystem.h_s_tendsto_mem _ (R.f_membership_mem hx')), e, RealValuedLattice.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrable_on_gt_rel_coord_le_with_zero {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) {d : ℝ}
    (h : ∀ r, f (FilteredColumnSystem.twoColumnTest x x' r) - r ≤ gaussianPositivePart d r) : IntegrableOn (fun r =>
      RealValuedLattice.rel (⟨_, R.f_membership_mem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.f_membership_mem hx'⟩)) (Set.Ioi 0) := by
  simp only [R.rel_eq_sub_coord_le_with_zero hx hx' hf]
  refine integrable_on_ioi_step_rank_integrals (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.diag_hx_le hx hx' r)) h
  simp only [← R.rel_eq_enn_real_enn_real hx hx' hf]
  exact ENNReal.toReal_mono (ClosedSubmoduleSystem.rel_distinct_s_membership (R.f_membership_mem hx) (ClosedSubmoduleSystem.h_s_tendsto_mem _ (R.f_membership_mem hx')))
    (R.T.rel_bound _ (ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem integral_identity_identity_coord_le_with_zero (hf : ColumnFunctionalAxioms Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 := by
  have e : (ShiftLattice.base : R.T.L Unit) = ⟨_, R.f_membership_mem hQ.zero⟩ :=
    Subtype.ext ((SubmoduleSystem.Sub.n_identity _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.f_membership_mem hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le (neg_nonpos.2 hs) (R.mem x hx)
    rwa [ClosedSubmoduleSystem.s_identity (R.mem x hx), R.T.scale_eq_shift_neg (-s) ⟨_, R.f_membership_mem hx⟩, neg_neg] at this
  · exact e ▸ R.integrable_on_gt_rel_coord_le_with_zero hx hQ.zero hf fun r => (hQ.sub_le_norm hp hx r).1
  · exact e ▸ R.integrable_on_gt_rel_coord_le_with_zero hQ.zero hx hf fun r => (hQ.sub_le_norm hp hx r).2
  · simpa only [neg_zero, ClosedSubmoduleSystem.s_identity (R.mem x hx)] using R.integral_identity_identity_partition_path hx hf 0
include hQ in
theorem c_distinct (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 :=
  R.integral_identity_identity_coord_le_with_zero hQ hf.b_gt (hf.exp_bound_piecewise_replicate_col h) hx
include hQ in
private theorem integral_identity_identity_private {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim s.v fun i => R.T.scale (-s.β i) (R.U (s.x i)))) = f (s.subInProof φ) := by
  rw [← R.value _ (FilteredColumnSystem.is_admissible_in_proof_piecewise_replicate_col hQ.zero hx φ), ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.univ_identity_sup_identity_eq _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← SubmoduleSystem.Sub.matrix_identity_tagged_functional_realization, ← SubmoduleSystem.Sub.matrix_eq_inl]
  congr 2
  funext i
  cases i <;> simp [FilteredColumnSystem.subInProof, R.U_zero]
include hQ in
theorem integral_identity_identity_step_rank_integrals {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hvImpl : ValuationSubringFintyCondition v) (a : κ → infinitePlaceInProof) (β : κ → ℝ) :
    R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (c * β i) (R.U (x' (a i)))) =
      c * R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toLatticeSystem.submodule_system_membership hvImpl fun i => ClosedSubmoduleSystem.h_s_tendsto_mem (β i) (R.f_membership_mem (hx (a i)))
  have hL' := R.T.toLatticeSystem.submodule_system_membership hvImpl fun i => ClosedSubmoduleSystem.h_s_tendsto_mem (c * β i) (R.f_membership_mem (hx' (a i)))
  refine tendsto_nhds_unique ((ClosedSubmoduleSystem.tendsto_gt_integral_identity hL').comp (tendsto_id.const_mul_atTop hc))
    (((ClosedSubmoduleSystem.tendsto_gt_integral_identity hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.integral_identity_identity_private hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.integral_identity_identity_private hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (FilteredColumnSystem.is_admissible_in_proof_piecewise_replicate_col (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, FilteredColumnSystem.subInProof]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem sub_eq_app (hf : ColumnFunctionalAxioms Q f) :
    ∃ a : R.T.Action (renamingGroup N), ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.sub_eq_app _ R.gen
    (fun (g : renamingGroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α hvImpl => by
      simpa only [one_mul] using R.integral_identity_identity_step_rank_integrals hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.aeval_iff_identity_value_nonneg _⟩ 1
        (fun v a β hvImpl => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, hvImpl⟩ g.2)
        one_pos v hvImpl (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (ClosedSubmoduleSystem.s_identity (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [PartitionPath.aeval_iff_identity_value_nonneg]
      exact (ClosedSubmoduleSystem.s_identity (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), ClosedSubmoduleSystem.single_eq_mul _ _ (R.mem _ p.1.2),
      fun g => ClosedSubmoduleSystem.single_eq_mul _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [ClosedSubmoduleSystem.s_identity (R.mem _ hx), ClosedSubmoduleSystem.s_identity (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : FilteredColumnSystem N Unit Bool, s.IsAdmissible Q → (s.scaleAndShiftColumn true q t).IsAdmissible Q → f (s.scaleAndShiftColumn true q t) = f s)
include H
private theorem integral_identity_identity_coord_le_with_zero_step_rank_integrals {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ (R.T.scale (-(β' + t)) (R.U x')).smul q) =
      R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) := by
  have hs := FilteredColumnSystem.star_identity_is_admissible hx hx' β β'
  have hs' : ((FilteredColumnSystem.starIdentity x β x' β').scaleAndShiftColumn true q t).IsAdmissible Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.integral_identity_eq_nat_abs hx hx', ← H _ hs hs', ← R.value _ hs', SubmoduleSystem.Sub.scalar_column_image_identity_s_membership, SubmoduleSystem.Sub.smul_eq_matrix, ← SubmoduleSystem.Sub.scalar_column_image_eq_matrix]
  simp [FilteredColumnSystem.scaleAndShiftColumn, FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submodule_system_eq_u]
include hQ
private theorem mem_closed {x : PartitionPath N} (hx : Q x) : R.T.LocSubmoduleConditionScalarSubmoduleMaps q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.f_membership_mem hx
  have hA := ClosedSubmoduleSystem.smul_membership q (R.T.scale_mem_C (-t) _ hC)
  have h₁ : (R.T.scale (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.integral_identity_identity_coord_le_with_zero_step_rank_integrals H hx hx 0 0
    rw [neg_zero, zero_add, ClosedSubmoduleSystem.s_identity hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (ClosedSubmoduleSystem.s_identity_s_membership hL
      (R.T.map_sup_mem _ _ (ClosedSubmoduleSystem.h_s_tendsto_mem _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.scale (-t) (R.U x)).smul q := ClosedSubmoduleSystem.s_bound hC hA fun φ => by
    have e := R.integral_identity_identity_coord_le_with_zero_step_rank_integrals H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, ClosedSubmoduleSystem.s_identity hC, R.U_zero, ← SubmoduleSystem.Sub.n_identity R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (ClosedSubmoduleSystem.s_identity_s_membership (ClosedSubmoduleSystem.isom_mem φ hA) (ClosedSubmoduleSystem.isom_mem φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [ClosedSubmoduleSystem.smul_identity _ _ (R.T.scale_mem_C _ _ hC), ← ClosedSubmoduleSystem.single_eq_mul _ _ hC, add_neg_cancel, ClosedSubmoduleSystem.s_identity hC]
private theorem smul_identity_coord_le_with_zero {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.scale t S :=
  ((R.U_zero ▸ R.mem_closed hQ H hQ.zero : R.T.LocSubmoduleConditionScalarSubmoduleMaps q t R.T.o).smul_gen R.gen
    (fun p => (R.mem_closed hQ H p.1.2).finrank_eq_submodule p.2) hS).eq
end Scalar
end ClosedSubUZeroData
theorem ClosedSubUZeroData.subgroup_equiv_prod {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData Q (Δ ℓ)) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    R.T.SubmoduleSystemSubCondition ℓ :=
  ClosedSubmoduleSystem.padic_val_int_dvd_hq (fun _ hS => R.smul_identity_coord_le_with_zero hQ (fun s => h.primeDefectAxioms.prime ℓ hℓ s true) hS) hℓ
theorem ClosedSubUZeroData.end_dep (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) : R.T.SubmoduleSystemSubConditionClosedSubmoduleSystem := by
  intro ι _ _ S hS q hq
  rw [← SubmoduleSystem.Sub.smul_eq_matrix, R.smul_identity_coord_le_with_zero hQ (fun s => h.unit s true q hq) hS, ClosedSubmoduleSystem.s_identity hS]

theorem BGtIsAdmissibleSubData.coord_le_with_zero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (x' : κ → PartitionPath N) (hs : s.IsAdmissible Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FilteredColumnSystem.twoColumnTest (s.x i) (x' i) 0) := by
  have := hf.b_gt.star_identity_bound (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.b_gt.star_identity_identity (hx' i) (hs.1 i), hf.b_gt.star_identity_eq_add (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FilteredColumnSystem.star_identity_is_admissible (hs.1 i) (hx' i) _ _)

end ArithmeticProofFramework
