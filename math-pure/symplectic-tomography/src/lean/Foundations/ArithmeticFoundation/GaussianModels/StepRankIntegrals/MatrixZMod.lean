-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RangeGtRel
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LimitsOfNonpositiveFunctions

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem to_real_add_mem (φ : ℝ) : T.scale φ (T.o.pow ι) ∈ T.C ι := T.scale_mem_C φ _ h_ss_identity_mem

theorem add_identity_matrix_z_mod (s t : ℝ) : T.scale s (T.scale t (T.o.pow ι)) = T.scale (s + t) (T.o.pow ι) := (single_eq_mul s t h_ss_identity_mem).symm

theorem rel_scale_eq_card_mul {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← rel_eq_enn_real (-φ) h_ss_identity_mem (to_real_add_mem φ), add_identity_matrix_z_mod, neg_add_cancel, s_identity h_ss_identity_mem,
    T.scale_eq_shift_neg (-φ) ⟨_, T.pow_mem ι⟩, neg_neg]
  exact (T.pow_le_shift_and_rel_eq φ ι h).2

theorem rel_le_enn_real_matrix_z_mod (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.rel_bound_enn_real ho _).trans (rel_scale_eq_card_mul h).le

theorem rel_scale_ne_top (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rel_le_enn_real_matrix_z_mod ho h)

theorem e_nn_real_identity_matrix_z_mod (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.normLeN S φ) = T.rel S (T.scale φ (T.o.pow ι)) := ENNReal.ofReal_toReal (rel_scale_ne_top ho h)

theorem value_nonneg_det_gt_from_blocks (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.normLeN S φ := ENNReal.toReal_nonneg

theorem e_nn_real_to_real_mono_le (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (rel_scale_ne_top ho h) (T.rel_bound_enn_real le _)

theorem rel_scale_add (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.scale φ (T.o.pow ι)) = T.rel S (T.subInProof φ B) + T.rel B (T.scale φ (T.o.pow ι)) := by
  rw [← T.rel_identity S, T.rel_add (le_sup_right : _ ≤ T.subInProof φ B) (sup_le_sup_right le _), subInProof, T.rel_identity,
    sup_comm S, T.rel_identity_trans le_sup_right]

def evalEqZeroCondNonemptyOfCardLe (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.scale φ (T.o.pow ι)) (T.scale (φ + ϑ) (T.o.pow ι))

theorem rel_identity_step_rank_integrals (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.scale (φ + ϑ) (T.o.pow ι)) = T.rel S (T.scale φ (T.o.pow ι)) + evalEqZeroCondNonemptyOfCardLe S φ ϑ := by
  have le : T.scale (φ + ϑ) (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := sub_add_cancel_sub_nonneg_le (le_add_of_nonneg_right h) h_ss_identity_mem
  rw [← T.rel_inf, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf, evalEqZeroCondNonemptyOfCardLe]
  congr 1
  exact T.rel_identity_anti (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem e_nn_real_bound_matrix_z_mod (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZeroCondNonemptyOfCardLe S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.rel_bound_enn_real inf_le_right _).trans_eq ?_
  rw [← add_identity_matrix_z_mod, rel_eq_enn_real φ h_ss_identity_mem (to_real_add_mem ϑ), rel_scale_eq_card_mul h]

theorem ne_top_of_le_ne_top_enn_real_ne (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZeroCondNonemptyOfCardLe S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e_nn_real_bound_matrix_z_mod S φ h)

theorem add_eq_to_real (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePosLimConstAddLe : 0 ≤ ϑ) :
    T.normLeN S (φ + ϑ) - T.normLeN S φ = (evalEqZeroCondNonemptyOfCardLe S φ ϑ).toReal := by
  rw [normLeN, rel_identity_step_rank_integrals S φ hValuePosLimConstAddLe, ENNReal.toReal_add (rel_scale_ne_top ho hφ) (ne_top_of_le_ne_top_enn_real_ne S φ hValuePosLimConstAddLe), normLeN,
    add_sub_cancel_left]

theorem add_bound_matrix_z_mod (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : evalEqZeroCondNonemptyOfCardLe S φ ϑ ≤ evalEqZeroCondNonemptyOfCardLe S (δ + φ) ϑ := by
  rw [evalEqZeroCondNonemptyOfCardLe, evalEqZeroCondNonemptyOfCardLe, ← rel_eq_enn_real δ ((T.C ι).inf_mem hS (to_real_add_mem φ)) (to_real_add_mem _), inf_mem_hs_eq δ hS (to_real_add_mem φ),
    add_identity_matrix_z_mod, add_identity_matrix_z_mod, add_assoc]
  exact T.rel_bound_enn_real (inf_le_inf_right _ (T.scale_le δ hδ S hS)) _

theorem subring_identity_matrix_z_mod (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    evalEqZeroCondNonemptyOfCardLe S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale (-φ) S) (T.scale ϑ (T.o.pow ι)) := by
  have hφ := T.scale_mem_C (-φ) S hS
  rw [← rel_eq_enn_real φ ((T.C ι).inf_mem h_ss_identity_mem hφ) (to_real_add_mem _), inf_mem_hs_eq φ h_ss_identity_mem hφ, ← single_eq_mul _ _ hS,
    add_neg_cancel, s_identity hS, add_identity_matrix_z_mod, inf_comm, evalEqZeroCondNonemptyOfCardLe]

theorem continuous_on_ici (ho : S ≤ T.o.pow ι) : ContinuousOn (T.normLeN S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := add_eq_to_real ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := evalEqZeroCondNonemptyOfCardLe S x (y - x))]
  · have := add_eq_to_real ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (e_nn_real_bound_matrix_z_mod S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convex_on_ici (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) := by
  refine convex_on_ici_limits_of_nonpositive_functions (continuous_on_ici ho) fun c h h₀ hc => ?_
  have h₁ := add_eq_to_real ho hc h₀
  have h₂ := add_eq_to_real ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (ne_top_of_le_ne_top_enn_real_ne S _ h₀) (add_bound_matrix_z_mod hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendsto_gt_at_top_enn_real (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => evalEqZeroCondNonemptyOfCardLe S φ t) atTop (𝓝 (T.rel S (T.scale t S))) := by
  have lim := (tendsto_gt_rel_range_gt_rel hS (T.scale_mem_C t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel_scale_add (T.scale_le t ht S hS) (φ + t)
  rw [rel_identity_step_rank_integrals S φ ht, add_comm φ t, ← add_identity_matrix_z_mod, rel_eq_enn_real t hS (to_real_add_mem φ), add_comm] at e
  change T.rel (T.subInProof (φ + t) S) (T.subInProof (φ + t) (T.scale t S)) = evalEqZeroCondNonemptyOfCardLe S φ t
  rw [(ENNReal.add_left_inj (rel_scale_ne_top ho hφ)).1 e, add_comm φ t, subInProof, sup_comm, subInProof,
    T.rel_identity_trans le_sup_right]

theorem rel_distinct_matrix_z_mod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendsto_gt_at_top_enn_real hS ho ht) fun φ => e_nn_real_bound_matrix_z_mod S φ ht)

variable (T) in
def matrixZMod (S : T.Sub ι) : ℝ := (T.rel S (T.scale 1 S)).toReal

theorem matrix_z_mod_nonneg (S : T.Sub ι) : 0 ≤ matrixZMod T S := ENNReal.toReal_nonneg

theorem rel_eq_enn_real_matrix_z_mod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * matrixZMod T S) := by
  have lin := mul_identity_limits_of_nonpositive_functions (l := fun a => (T.rel S (T.scale a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [matrixZMod, ← lin, ENNReal.ofReal_toReal (rel_distinct_matrix_z_mod hS ho ht)]
  · rw [← ENNReal.toReal_add (rel_distinct_matrix_z_mod hS ho ha) (rel_distinct_matrix_z_mod hS ho hb),
      T.rel_add (sub_add_cancel_sub_nonneg_le (le_add_of_nonneg_right hb) hS) (T.scale_le a ha S hS), single_eq_mul a b hS,
      rel_eq_enn_real a hS (T.scale_mem_C b S hS)]

theorem tendsto_gt_at_top_matrix_z_mod_step_rank_integrals (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.normLeN S (φ + t) - T.normLeN S φ) atTop (𝓝 (t * matrixZMod T S)) := by
  have lim := (ENNReal.tendsto_toReal (rel_distinct_matrix_z_mod hS ho ht)).comp (tendsto_gt_at_top_enn_real hS ho ht)
  rw [rel_eq_enn_real_matrix_z_mod hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (matrix_z_mod_nonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (add_eq_to_real ho hφ ht).symm)

theorem tendsto_gt_at_top_matrix_z_mod (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (matrixZMod T S)) := by
  refine tendsto_gt_at_top_limits_of_nonpositive_functions (convex_on_ici hS ho) (value_nonneg_det_gt_from_blocks S) (fun φ hφ => ?_)
    (by simpa using tendsto_gt_at_top_matrix_z_mod_step_rank_integrals hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (matrix_z_mod_nonneg S)) ?_
  rw [← rel_eq_enn_real_matrix_z_mod hS ho hφ]
  exact T.rel_bound S ((monotone_in_proof φ hS h_ss_identity_mem).2 ho)

theorem matrix_z_mod_bound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : matrixZMod T S ≤ matrixZMod T S' :=
  le_of_tendsto_of_tendsto (tendsto_gt_at_top_matrix_z_mod hS (le.trans ho)) (tendsto_gt_at_top_matrix_z_mod hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (e_nn_real_to_real_mono_le ho le hφ) hφ)

theorem matrix_z_mod_identity_step_rank_integrals (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    matrixZMod T (S ⊔ S') + matrixZMod T (S ⊓ S') = matrixZMod T S + matrixZMod T S' := by
  have e := T.rel_identity_unit (T.scale_le 1 zero_le_one S hS) (T.scale_le 1 zero_le_one S' hS')
  rw [← sup_mem_hs_eq 1 hS hS', ← inf_mem_hs_eq 1 hS hS'] at e
  rw [matrixZMod, matrixZMod, matrixZMod, matrixZMod, ← ENNReal.toReal_add (rel_distinct_matrix_z_mod hS ho zero_le_one)
    (rel_distinct_matrix_z_mod hS' ho' zero_le_one), e, ENNReal.toReal_add
    (rel_distinct_matrix_z_mod ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (rel_distinct_matrix_z_mod ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem mono_identity_le (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubmoduleSystem.Sub.mono_identity g ho).trans (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le g _)

theorem submodule_system_membership_matrix_z_mod (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubmoduleSystem.Sub.comap g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_C g S hS ⊥ (T.bot_mem' κ)

theorem matrix_z_mod_identity_matrix (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    matrixZMod T S = matrixZMod T (S.map g) + matrixZMod T (S ⊓ SubmoduleSystem.Sub.comap g ⊥) := by
  have e : T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 S) =
      T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
    rw [comap_submodule_identity_range_gt_rel 1 g hS (T.bot_mem' κ), sub_eq_bot_range_gt_rel]
    exact T.rel_identity_anti (by rw [inf_comm (T.scale 1 S), ← inf_assoc, inf_right_idem])
  rw [matrixZMod, T.rel_identity_enn_real g (T.scale_le 1 zero_le_one S hS), e, ← map_matrix_eq_units 1 g hS, ENNReal.toReal_add
    (rel_distinct_matrix_z_mod (T.map_mem_C g S hS) (mono_identity_le g ho) zero_le_one)
    (rel_distinct_matrix_z_mod (submodule_system_membership_matrix_z_mod g hS) (inf_le_left.trans ho) zero_le_one), matrixZMod, matrixZMod]

theorem rel_identity_matrix_z_mod (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t (T.o.pow ι)) = T.rel S (T.scale t S) := by rw [← h.2.2 t ht, T.rel_inf]

theorem matrix_z_mod_identity_matrix_z_mod (h : T.IsPure S) : T.localRank S = matrixZMod T S := by rw [localRank, rel_identity_matrix_z_mod h zero_le_one, matrixZMod]

theorem rel_eq_enn_real_trans (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := by rw [rel_eq_enn_real_matrix_z_mod h.1 h.2.1 ht, matrix_z_mod_identity_matrix_z_mod h]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
