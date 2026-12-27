-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem

structure ClosedMatrixIdentityGrpOverCmpData (T : ClosedSubmoduleSystem) (𝔏 : Type) [CompleteRankLattice 𝔏] where
  matrixIdentityCmpPure : totalRank 𝔏 = 1
  specialize : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (specialize S)
  hGrpOverIdentityGeometryPlace : ∀ S, T.localRank (specialize S) = val S

namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem n_identity_mem : T.o ∈ T.L Unit := n_identity T.o ▸ T.pow_mem Unit
theorem lub_mem : T.o ∈ T.C Unit := T.L_le_C Unit n_identity_mem
theorem shift_neg_neg_eq : (L2Point.o : T.toLatticeSystem.X).pt.1 = T.o := n_identity T.o
theorem shift_identity_cmp_pure (r : ℝ) (A : T.L Unit) : (ShiftLattice.shift r A).1 = T.scale (-r) A.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]; rfl
theorem rank_eq_one_cmp_pure : ShiftLattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem f_eq_g_cmp_pure {F G : T.toLatticeSystem.X} (h : F.pt.1 = G.pt.1) : F = G := L2Point.ext (Subtype.ext h)
theorem integral_identity_bound_cmp_pure {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toLatticeSystem.logIndex A ≤ T.toLatticeSystem.logIndex B :=
  (T.toLatticeSystem.strict_mono_gt_integral_identity ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem a_identity_cmp_pure {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.scale (-c) (T.scale c A) = A := by
  rw [← single_eq_mul _ _ hA, neg_add_cancel, s_identity hA]
theorem integral_identity_identity_cmp_pure (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex (F.pt.1 ⊓ T.scale (-r) G.pt.1) := by
  rw [← shift_identity_cmp_pure]; rfl
theorem integral_identity_identity_filtration_heights (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex (F.pt.1 ⊔ T.scale (-r) G.pt.1) - T.toLatticeSystem.logIndex (T.scale (-r) G.pt.1) := by
  rw [← shift_identity_cmp_pure, L2Point.shiftedRelativeRank, RealValuedLattice.rel_eq_sub_directed_partial_sups]; rfl

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem mv_polynomial_ne_is_homogeneous (S : 𝔏) : P.specialize S ∈ T.C Unit := (P.pure S).1
theorem sub_identity_mono_le (S : 𝔏) : P.specialize S ≤ T.o := n_identity T.o ▸ (P.pure S).2.1
theorem realize_top : P.specialize ⊤ = T.o := by
  rw [← n_identity T.o]
  refine (P.pure ⊤).eq_of_le_of_local_rank_ge is_pure_pow_and_rank.1 (P.pure ⊤).2.1 ?_
  rw [is_pure_pow_and_rank.2, P.hGrpOverIdentityGeometryPlace, ← totalRank, P.matrixIdentityCmpPure]
  simp
theorem sub_eq_bot : P.specialize ⊥ = ⊥ :=
  (sub_eq_zero_direct_sum_submodules.1.eq_of_le_of_local_rank_ge (P.pure ⊥) bot_le (by rw [sub_eq_zero_direct_sum_submodules.2, P.hGrpOverIdentityGeometryPlace, CompleteRankLattice.val_bot])).symm

def RangeStepConditionInfMemTerm (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.scale (-β) (P.specialize (s β))) n

theorem grp_over_eq_enn_real (hs : AntiAntitoneLowAntiData s) : ∃ n ∈ T.L Unit, P.RangeStepConditionInfMemTerm s n ∧ T.toLatticeSystem.logIndex n = ∫ β, subMembership s β := by
  have e : (fun β => T.localRank (P.specialize (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = subMembership s := by
    funext β
    simp [subMembership, P.hGrpOverIdentityGeometryPlace, P.matrixIdentityCmpPure]
  have anti : Antitone fun β => P.specialize (s β) := P.specialize.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, integralIdentity⟩ := range_eq_card (fun β => P.pure (s β)) anti (e ▸ hs.integrable_sub_membership)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, is_lub_gt_direct_sum_submodules (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.realize_top, n_identity]⟩ sup hn, e ▸ integralIdentity⟩

variable {P}
theorem RangeStepConditionInfMemTerm.le (h : P.RangeStepConditionInfMemTerm s n) (β : ℝ) : T.scale (-β) (P.specialize (s β)) ≤ n := h.1 (mem_range_self β)
theorem RangeStepConditionInfMemTerm.x_le_y (h : P.RangeStepConditionInfMemTerm s n) {U : T.Sub Unit} (hU : ∀ β, T.scale (-β) (P.specialize (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem RangeStepConditionInfMemTerm.app_membership (h : P.RangeStepConditionInfMemTerm s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.grp_over_eq_enn_real hs
  h'.unique h ▸ hm
theorem RangeStepConditionInfMemTerm.n_membership_cmp_pure (h : P.RangeStepConditionInfMemTerm s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.C Unit := T.L_le_C Unit (h.app_membership hs)
theorem RangeStepConditionInfMemTerm.integral_identity (h : P.RangeStepConditionInfMemTerm s n) (hs : AntiAntitoneLowAntiData s) : T.toLatticeSystem.logIndex n = ∫ β, subMembership s β :=
  let ⟨_, _, h', hvImpl⟩ := P.grp_over_eq_enn_real hs
  h'.unique h ▸ hvImpl
theorem RangeStepConditionInfMemTerm.mono (h : P.RangeStepConditionInfMemTerm s n) (h' : P.RangeStepConditionInfMemTerm s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.x_le_y fun β => ((monotone_in_proof _ (P.mv_polynomial_ne_is_homogeneous _) (P.mv_polynomial_ne_is_homogeneous _)).2 (P.specialize.monotone (le β))).trans (h'.le β)

private theorem RangeStepConditionInfMemTerm.b_le_pow_cmp_pure {c : ℝ} (h : P.RangeStepConditionInfMemTerm (fun β => s (β - c)) n') (h' : P.RangeStepConditionInfMemTerm s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.scale (-c) n :=
  h.x_le_y fun β => by
    rw [show -β = -c + -(β - c) by ring, single_eq_mul _ _ (P.mv_polynomial_ne_is_homogeneous _)]
    exact (monotone_in_proof _ (T.scale_mem_C _ _ (P.mv_polynomial_ne_is_homogeneous _)) hn).2 (h'.le _)

theorem RangeStepConditionInfMemTerm.finrank_eq_submodule (h : P.RangeStepConditionInfMemTerm s n) (hs : AntiAntitoneLowAntiData s) (c : ℝ) : P.RangeStepConditionInfMemTerm (fun β => s (β - c)) (T.scale (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.grp_over_eq_enn_real (hs.intermediate_field_gt c)
  have hmC := T.L_le_C Unit hm
  have back : n ≤ T.scale (- -c) m := RangeStepConditionInfMemTerm.b_le_pow_cmp_pure (s := fun β => s (β - c)) (by simpa using h) h' hmC
  have := (monotone_in_proof (-c) (h.n_membership_cmp_pure hs) (T.scale_mem_C _ _ hmC)).2 back
  rw [neg_neg, a_identity_cmp_pure hmC] at this
  rwa [le_antisymm this (h'.b_le_pow_cmp_pure h (h.n_membership_cmp_pure hs))]

theorem RangeStepConditionInfMemTerm.submodule_eq_top (h : P.RangeStepConditionInfMemTerm s n) (h' : P.RangeStepConditionInfMemTerm s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.RangeStepConditionInfMemTerm (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.scale (-β) (P.specialize (s β ⊔ s' β)) = T.scale (-β) (P.specialize (s β)) ⊔ T.scale (-β) (P.specialize (s' β)) := fun β => by
    rw [← sup_mem_hs_eq _ (P.mv_polynomial_ne_is_homogeneous _) (P.mv_polynomial_ne_is_homogeneous _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.specialize.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.specialize.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.x_le_y fun β => le_sup_left.trans (hU' β)) (h'.x_le_y fun β => le_sup_right.trans (hU' β))

theorem RangeStepConditionInfMemTerm.mv_polynomial_identity_cmp_pure (h : P.RangeStepConditionInfMemTerm s n) (hs : AntiAntitoneLowAntiData s) : ∃ F : T.toLatticeSystem.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.filter_le_pow
  refine ClosedSubmoduleSystem.mv_polynomial_identity_cmp_pure (h.app_membership hs) (φ := R) ⟨?_, h.x_le_y fun β => ?_⟩
  · simpa only [low _ le_rfl, P.realize_top, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((monotone_in_proof _ (P.mv_polynomial_ne_is_homogeneous _) lub_mem).2 (P.sub_identity_mono_le _)).trans (sub_add_cancel_sub_nonneg_le (neg_le_neg hβ) lub_mem)
    · rw [high β hβ, P.sub_eq_bot, sub_eq_bot_range_gt_rel]
      exact bot_le

theorem step_in_proof_inf_mem_term : P.RangeStepConditionInfMemTerm (0 : L2Filtration 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [step_eq_bot]
    split_ifs with h
    · rw [P.realize_top]
      exact T.scale_le _ (neg_nonneg.2 h) _ lub_mem
    · rw [P.sub_eq_bot, sub_eq_bot_range_gt_rel]
      exact bot_le
  · simpa only [step_eq_bot, le_refl, ite_true, P.realize_top, neg_zero, s_identity lub_mem] using hU (mem_range_self 0)

variable {y y' : L2Filtration 𝔏} {F G : T.toLatticeSystem.X}

theorem RangeStepConditionInfMemTerm.ioc_bound_cmp_pure (h : P.RangeStepConditionInfMemTerm y.step F.pt.1) (h' : P.RangeStepConditionInfMemTerm y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (r : ℝ) : L2Point.shiftedRelativeRank F G r ≤ L2Filtration.integratedRelativeRank y y' r := by
  obtain ⟨m, hm, hj, integralIdentity⟩ := P.grp_over_eq_enn_real (hy.degree_of_le_n (hy'.intermediate_field_gt r))
  have le : m ≤ F.pt.1 ⊓ T.scale (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.finrank_eq_submodule hy' r) fun _ => inf_le_right)
  rw [integral_identity_identity_cmp_pure, L2Filtration.integratedRelativeRank, hy.rel_eq_sub_membership (hy'.intermediate_field_gt r), ← integralIdentity, h.integral_identity hy]
  exact sub_le_sub_left (integral_identity_bound_cmp_pure hm ((T.L Unit).inf_mem F.pt.2 (h_s_tendsto_mem _ G.pt.2)) le) _

theorem RangeStepConditionInfMemTerm.max_identity_det_gt_from_blocks (h : P.RangeStepConditionInfMemTerm y.step F.pt.1) (h' : P.RangeStepConditionInfMemTerm y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = L2Filtration.integratedRelativeRank y y' r := by
  rw [integral_identity_identity_filtration_heights, L2Filtration.integratedRelativeRank, hy.rel_eq_sub_membership_of_apply (hy'.intermediate_field_gt r), (h'.finrank_eq_submodule hy' r).integral_identity (hy'.intermediate_field_gt r),
    (h.submodule_eq_top (h'.finrank_eq_submodule hy' r) fun _ => cmp _ _).integral_identity (hy.submodule_eq_top (hy'.intermediate_field_gt r))]

theorem RangeStepConditionInfMemTerm.filter_le_dist (h : P.RangeStepConditionInfMemTerm y.step F.pt.1) (h' : P.RangeStepConditionInfMemTerm y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) : dist F G ≤ dist y y' := by
  rw [L2Point.dist_eq_ioi, L2Filtration.dist_eq_ioi]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((L2Point.integrable_on_ioi F G).add (L2Point.integrable_on_ioi G F))
    ((hy.integrable_on_ioi hy').add (hy'.integrable_on_ioi hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.ioc_bound_cmp_pure h' hy hy' r) (h'.ioc_bound_cmp_pure h hy' hy r)

theorem RangeStepConditionInfMemTerm.dist_identity_filtration_step_cardinality (h : P.RangeStepConditionInfMemTerm y.step F.pt.1) (h' : P.RangeStepConditionInfMemTerm y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [L2Point.dist_eq_ioi, L2Filtration.dist_eq_ioi, h.max_identity_det_gt_from_blocks h' hy hy' cmp, h'.max_identity_det_gt_from_blocks h hy' hy fun a b => (cmp b a).symm]

theorem RangeStepConditionInfMemTerm.dist_identity_cmp_pure (h : P.RangeStepConditionInfMemTerm y.step F.pt.1) (hy : AntiAntitoneLowAntiData y.step) : dist F L2Point.o = radius y := by
  refine h.dist_identity_filtration_step_cardinality (shift_neg_neg_eq (T := T) ▸ step_in_proof_inf_mem_term) hy anti_in_proof.of_apply_in_proof fun a b => ?_
  rw [step_eq_bot]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem continuous_gt_grp_over : ∃ hMapGeometryPlace : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMapGeometryPlace ∧
    ∀ y : L2Filtration 𝔏, (range y.step).Finite → P.RangeStepConditionInfMemTerm y.step (hMapGeometryPlace y).pt.1 := by
  have ex : ∀ y : {y : L2Filtration 𝔏 | (range y.step).Finite}, ∃ F : T.toLatticeSystem.X, P.RangeStepConditionInfMemTerm y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.grp_over_eq_enn_real (step_in_proof_of_apply y.2)
    obtain ⟨F, rfl⟩ := hn.mv_polynomial_identity_cmp_pure (step_in_proof_of_apply y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have eval_bound_in_proof : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).filter_le_dist (hf y') (step_in_proof_of_apply y.2) (step_in_proof_of_apply y'.2)
  refine ⟨dense_range_in_proof.extend f,
    (dense_range_in_proof.uniformContinuous_extend eval_bound_in_proof.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dense_range_in_proof.extend_eq eval_bound_in_proof.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework
