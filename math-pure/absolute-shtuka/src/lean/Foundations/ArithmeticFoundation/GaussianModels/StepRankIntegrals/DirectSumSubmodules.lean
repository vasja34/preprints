-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RangeGtRel
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AlgebraMapIff
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubalgebraIsFractionRingCondition

universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_on_ici (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) :=
  SubalgebraIsFractionRingCondition.convex_on_ici hS ho
private theorem IsPure.rel_eq_enn_real_direct_sum_submodules (h : T.IsPure S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.localRank S) :=
  (rel_identity_matrix_z_mod h hφ).trans (rel_eq_enn_real_trans h hφ)
private theorem value_nonneg_direct_sum_submodules (S : T.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg
private theorem matrix_z_mod_tendsto_nhds_unique (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * r) :
    T.IsPure S := by
  have hr : matrixZMod T S = r := tendsto_nhds_unique (tendsto_gt_at_top_matrix_z_mod hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.scale t S ≤ S ⊓ T.scale t (T.o.pow ι) := le_inf (T.scale_le t ht S hS) ((monotone_in_proof t hS h_ss_identity_mem).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf, rel_eq_enn_real_matrix_z_mod hS ho ht, ← e_nn_real_identity_matrix_z_mod ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem mul_identity_direct_sum_submodules (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.IsPure S ↔ ∀ φ, 0 ≤ φ → T.normLeN S φ = φ * T.localRank S :=
  ⟨fun h φ hφ => by rw [normLeN, h.rel_eq_enn_real_direct_sum_submodules hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (value_nonneg_direct_sum_submodules S))],
    matrix_z_mod_tendsto_nhds_unique hS ho⟩
theorem is_pure_pow_and_rank : T.IsPure (T.o.pow ι) ∧ T.localRank (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨h_ss_identity_mem, le_rfl, fun t ht => inf_eq_right.2 (T.scale_le t ht _ h_ss_identity_mem)⟩, by
    rw [localRank, rel_scale_eq_card_mul zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem sub_eq_zero_direct_sum_submodules : T.IsPure (⊥ : T.Sub ι) ∧ T.localRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, sub_eq_bot_range_gt_rel]⟩, by
    rw [localRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
theorem IsPure.degree_of_le_n (h : T.IsPure S) (h' : T.IsPure S') : T.IsPure (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_mem_hs_eq t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem IsPure.comap_submodule_direct_sum_submodules (h : T.IsPure S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S ⊓ B.comap g) := by
  refine ⟨T.inf_comap_mem_C g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.scale t (T.o.pow ι) ≤ (T.scale t (T.o.pow κ)).comap g := by
    rw [← SubmoduleSystem.Sub.comap_submodule_iff, ← map_matrix_eq_units t g h_ss_identity_mem]
    exact (monotone_in_proof t (T.map_mem_C g _ h_ss_identity_mem) h_ss_identity_mem).2 (mono_identity_le g le_rfl)
  rw [comap_submodule_identity_range_gt_rel t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem IsPure.specialize_direct_sum (h : T.IsPure S) {B : T.Sub κ} (hB : T.IsPure B) :
    T.IsPure (S.directSum B) ∧ T.localRank (S.directSum B) = T.localRank S + T.localRank B := by
  have e : ∀ t, T.scale t (T.o.pow (ι ⊕ κ)) = (T.scale t (T.o.pow ι)).directSum (T.scale t (T.o.pow κ)) := fun t => by
    rw [SubmoduleSystem.Sub.direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_range_gt_rel t h_ss_identity_mem h_ss_identity_mem]
  refine ⟨⟨T.directSum_mem_C S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [SubmoduleSystem.Sub.direct_sum_submodules_identity_rel_bound]
    exact SubmoduleSystem.Sub.direct_sum_submodules_bound h.2.1 hB.2.1
  · rw [e, SubmoduleSystem.Sub.direct_sum_submodules_identity_order_on_submodules, h.2.2 t ht, hB.2.2 t ht, direct_sum_submodules_identity_range_gt_rel t h.1 hB.1]
  · rw [localRank, e, T.rel_identity_filtration_heights, ENNReal.toReal_add (rel_scale_ne_top h.2.1 zero_le_one)
      (rel_scale_ne_top hB.2.1 zero_le_one), localRank, localRank]
private theorem IsPure.rel_eq_enn_real_step_rank_integrals (h : T.IsPure S) (h' : T.IsPure S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') = ENNReal.ofReal (φ * (T.localRank S - T.localRank S')) := by
  have e := rel_scale_add le φ
  rw [h.rel_eq_enn_real_direct_sum_submodules hφ, h'.rel_eq_enn_real_direct_sum_submodules hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (value_nonneg_direct_sum_submodules S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem IsPure.eq_of_le_of_local_rank_ge (h : T.IsPure S) (h' : T.IsPure S') (le : S ≤ S') (e : T.localRank S' ≤ T.localRank S) : S = S' :=
  le_antisymm le <| s_bound h'.1 h.1 fun φ => T.strict <| by
    rw [h'.rel_eq_enn_real_step_rank_integrals h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem IsPure.rel_eq_enn_real (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := rel_eq_enn_real_trans h ht
theorem IsPure.rel_le_enn_real_direct_sum_submodules (h : T.IsPure S) (h' : T.IsPure S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.subInProof φ S') ≤ ENNReal.ofReal (φ * (T.localRank S - T.localRank (S ⊓ S'))) :=
  (T.rel_bound S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_eq_enn_real_step_rank_integrals (h.degree_of_le_n h') inf_le_left hφ)

private theorem range_ge_inr_bound (hS : S ∈ T.C ι) :
    T.SubSubConditionCondition (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S) (T.pureHull S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.pureHull S) (T.subInProof φ (T.o.pow ι ⊓ T.scale (-t) S))) atTop (𝓝 0) :=
  range_gt_rel_step_rank_integrals (fun _ => (T.C ι).inf_mem h_ss_identity_mem (T.scale_mem_C _ S hS))
    (fun _ _ h => inf_le_inf_left _ (sub_add_cancel_sub_nonneg_le (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) h_ss_identity_mem fun _ => inf_le_left
private theorem rel_identity_direct_sum_submodules (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.pureHull S) (T.scale φ (T.o.pow ι)) = T.rel S (T.scale φ S) := by
  have lim := ((range_ge_inr_bound hS).2 φ).add ((tendsto_gt_at_top_enn_real hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, subring_identity_matrix_z_mod hS]
  exact rel_scale_add ((range_ge_inr_bound hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem inr_bound_eq_matrix_z_mod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.localRank (T.pureHull S) = matrixZMod T S := by
  rw [localRank, rel_identity_direct_sum_submodules hS ho zero_le_one, matrixZMod]
theorem inr_bound_bound (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.IsPure (T.pureHull S) ∧ S ≤ T.pureHull S ∧
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (T.localRank (T.pureHull S))) := by
  obtain ⟨mem, up, least⟩ := (range_ge_inr_bound hS).1
  refine ⟨matrix_z_mod_tendsto_nhds_unique mem (least _ h_ss_identity_mem (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := matrixZMod T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), inr_bound_eq_matrix_z_mod hS ho ▸ tendsto_gt_at_top_matrix_z_mod hS ho⟩
  · rw [normLeN, rel_identity_direct_sum_submodules hS ho hφ, rel_eq_enn_real_matrix_z_mod hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (matrix_z_mod_nonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, s_identity hS, le_inf_iff, le_refl, and_true] using ho
theorem pure_hull_le (hS : S ∈ T.C ι) (h' : T.IsPure S') (le : S ≤ S') : T.pureHull S ≤ S' := by
  refine (range_ge_inr_bound hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.scale_mem_C (-t) S hS
  rw [← monotone_in_proof t ((T.C ι).inf_mem h_ss_identity_mem ht) h'.1, inf_mem_hs_eq t h_ss_identity_mem ht, ← single_eq_mul _ _ hS, add_neg_cancel,
    s_identity hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem inr_bound_identity_pos_submodule_equiv_tendsto_locally_data (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.pureHull (S ⊓ S') = T.pureHull S ⊓ T.pureHull S' := by
  obtain ⟨p, le, -⟩ := inr_bound_bound hS ho
  obtain ⟨p', le', -⟩ := inr_bound_bound hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (inr_bound_bound hi (inf_le_left.trans ho)).1.eq_of_le_of_local_rank_ge (p.degree_of_le_n p') (pure_hull_le hi (p.degree_of_le_n p') (inf_le_inf le le')) ?_
  have e := matrix_z_mod_identity_step_rank_integrals p.1 p.2.1 p'.1 p'.2.1
  rw [← matrix_z_mod_identity_matrix_z_mod p, ← matrix_z_mod_identity_matrix_z_mod p', inr_bound_eq_matrix_z_mod hS ho, inr_bound_eq_matrix_z_mod hS' ho', ← matrix_z_mod_identity_step_rank_integrals hS ho hS' ho'] at e
  rw [inr_bound_eq_matrix_z_mod hi (inf_le_left.trans ho), matrix_z_mod_identity_matrix_z_mod (p.degree_of_le_n p')]
  linarith [matrix_z_mod_bound ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem inr_bound_identity_pure (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.pureHull ((T.pureHull S).map g) = T.pureHull (S.map g) := by
  obtain ⟨p, le, -⟩ := inr_bound_bound hS ho
  obtain ⟨q, le', -⟩ := inr_bound_bound (T.map_mem_C g _ p.1) (mono_identity_le g p.2.1)
  have hg := T.map_mem_C g S hS
  refine ((inr_bound_bound hg (mono_identity_le g ho)).1.eq_of_le_of_local_rank_ge q (pure_hull_le hg q ((SubmoduleSystem.Sub.mono_identity g le).trans le')) ?_).symm
  have e := matrix_z_mod_identity_matrix g p.1 p.2.1
  rw [← matrix_z_mod_identity_matrix_z_mod p, inr_bound_eq_matrix_z_mod hS ho, matrix_z_mod_identity_matrix g hS ho] at e
  rw [inr_bound_eq_matrix_z_mod hg (mono_identity_le g ho), inr_bound_eq_matrix_z_mod (T.map_mem_C g _ p.1) (mono_identity_le g p.2.1)]
  linarith [matrix_z_mod_bound (submodule_system_membership_matrix_z_mod g hS) (submodule_system_membership_matrix_z_mod g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem inr_bound_identity_direct_sum_submodules (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.localRank (T.pureHull S) = T.localRank (T.pureHull (S.map g)) + T.localRank (T.pureHull (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
  rw [inr_bound_eq_matrix_z_mod hS ho, inr_bound_eq_matrix_z_mod (T.map_mem_C g S hS) (mono_identity_le g ho), inr_bound_eq_matrix_z_mod (submodule_system_membership_matrix_z_mod g hS) (inf_le_left.trans ho),
    matrix_z_mod_identity_matrix g hS ho]
theorem inr_bound_identity_step_rank_integrals (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.localRank (T.pureHull (S ⊔ S')) + T.localRank (T.pureHull (S ⊓ S')) = T.localRank (T.pureHull S) + T.localRank (T.pureHull S') := by
  rw [inr_bound_eq_matrix_z_mod hS ho, inr_bound_eq_matrix_z_mod hS' ho', inr_bound_eq_matrix_z_mod ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    inr_bound_eq_matrix_z_mod ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), matrix_z_mod_identity_step_rank_integrals hS ho hS' ho']

theorem range_eq_card {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  SubalgebraIsFractionRingCondition.range_eq_card hA anti int

theorem is_lub_gt_direct_sum_submodules {A : ℝ → T.Sub ι} (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.scale (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exists_is_lub (Set.forall_mem_range.2 fun b => T.scale_mem_C (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.L_le_C ι hN) lub.1).trans (lub.2 hU)⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
