-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ClosedSubmoduleSystem
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem h_ss_identity_mem : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
theorem s_bound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.subInProof φ S') : S ≤ S' :=
  StrictSupLeSupRightTheory.s_bound hS hS' h
theorem s_identity (hS : S ∈ T.C ι) : T.scale 0 S = S :=
  StrictSupLeSupRightTheory.s_identity_sub_eq_app (T.scale_mem_C 0 S hS) hS fun φ => by
    rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app 0 φ hS, StrictSupLeSupRightTheory.s_identity_shift_under_scaling (StrictSupLeSupRightTheory.h_s_mem _ hS), sub_zero]
theorem single_eq_mul (s t : ℝ) (hS : S ∈ T.C ι) : T.scale (s + t) S = T.scale s (T.scale t S) :=
  StrictSupLeSupRightTheory.s_identity_sub_eq_app (T.scale_mem_C _ S hS) (T.scale_mem_C s _ (T.scale_mem_C t S hS)) fun φ => by
    rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app _ φ hS, StrictSupLeSupRightTheory.sub_identity_sub_eq_app s φ (T.scale_mem_C t S hS), StrictSupLeSupRightTheory.sub_identity_sub_eq_app t _ hS,
      StrictSupLeSupRightTheory.add_identity_shift_under_scaling s t (StrictSupLeSupRightTheory.h_s_mem _ hS), sub_sub]
private theorem a_identity_cmp_pure (t : ℝ) (hS : S ∈ T.C ι) : T.scale (-t) (T.scale t S) = S := by
  rw [← single_eq_mul _ _ hS, neg_add_cancel, s_identity hS]
private theorem s_identity_range_gt_rel (t : ℝ) (hS : S ∈ T.C ι) : T.scale t (T.scale (-t) S) = S := by
  rw [← single_eq_mul _ _ hS, add_neg_cancel, s_identity hS]
private theorem s_bound_hs_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.scale t S ≤ T.scale t S' :=
  s_bound (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') fun n => (StrictSupLeSupRightTheory.is_admissible_refl_le n _).trans <| by
    rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app t _ hS, StrictSupLeSupRightTheory.sub_identity_sub_eq_app t _ hS']
    exact StrictSupLeSupRightTheory.shift_identity_hs_le t (StrictSupLeSupRightTheory.h_s_mem _ hS) (StrictSupLeSupRightTheory.h_s_mem _ hS') (StrictSupLeSupRightTheory.sup_le_sup_right_le _ h)
theorem monotone_in_proof (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ T.scale t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, s_bound_hs_le t hS hS'⟩
  simpa only [a_identity_cmp_pure t hS, a_identity_cmp_pure t hS'] using s_bound_hs_le (-t) (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') h
private theorem iff_monotone_hs (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ S' ↔ S ≤ T.scale (-t) S' := by
  rw [← monotone_in_proof t hS (T.scale_mem_C _ S' hS'), s_identity_range_gt_rel t hS']
private theorem iff_monotone_hs_range_gt_rel (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.scale t S' ↔ T.scale (-t) S ≤ S' := by
  rw [← monotone_in_proof t (T.scale_mem_C _ S hS) hS', s_identity_range_gt_rel t hS]
theorem sub_add_cancel_sub_nonneg_le {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.scale t S ≤ T.scale s S := by
  rw [← sub_add_cancel t s, single_eq_mul _ _ hS]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.scale_mem_C s S hS)
theorem sub_eq_bot_range_gt_rel (t : ℝ) : T.scale t (⊥ : T.Sub ι) = ⊥ :=
  StrictSupLeSupRightTheory.s_identity_sub_eq_app (T.scale_mem_C t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app t φ (T.bot_mem' ι), subInProof, subInProof, bot_sup_eq, bot_sup_eq, StrictSupLeSupRightTheory.add_identity_matrix_z_mod]
theorem sup_mem_hs_eq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊔ S') = T.scale t S ⊔ T.scale t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm
    ((iff_monotone_hs t hs ht).2 (sup_le ((iff_monotone_hs t hS ht).1 le_sup_left) ((iff_monotone_hs t hS' ht).1 le_sup_right)))
    (sup_le (s_bound_hs_le t hS hs le_sup_left) (s_bound_hs_le t hS' hs le_sup_right))
theorem inf_mem_hs_eq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊓ S') = T.scale t S ⊓ T.scale t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm (le_inf (s_bound_hs_le t hs hS inf_le_left) (s_bound_hs_le t hs hS' inf_le_right))
    ((iff_monotone_hs_range_gt_rel t ht hs).2 (le_inf ((iff_monotone_hs_range_gt_rel t ht hS).1 inf_le_left) ((iff_monotone_hs_range_gt_rel t ht hS').1 inf_le_right)))
theorem map_matrix_eq_units (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.scale t (S.map g) = (T.scale t S).map g := by
  have hg := T.map_mem_C g S hS
  refine StrictSupLeSupRightTheory.s_identity_sub_eq_app (T.scale_mem_C t _ hg) (T.map_mem_C g _ (T.scale_mem_C t S hS)) fun φ => ?_
  rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app t φ hg, StrictSupLeSupRightTheory.monotone_submodule_system_eq, StrictSupLeSupRightTheory.shift_identity_matrix_eq t g (StrictSupLeSupRightTheory.h_s_mem _ hS) (StrictSupLeSupRightTheory.h_s_mem_shift_under_scaling _), StrictSupLeSupRightTheory.add_identity_matrix_z_mod,
    StrictSupLeSupRightTheory.monotone_submodule_system_eq, StrictSupLeSupRightTheory.sub_identity_sub_eq_app t φ hS]
theorem comap_submodule_identity_range_gt_rel (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S ⊓ B.comap g) = T.scale t S ⊓ (T.scale t B).comap g := by
  have hs := T.inf_comap_mem_C g S hS B hB
  have ht := T.inf_comap_mem_C g _ (T.scale_mem_C t S hS) _ (T.scale_mem_C t B hB)
  refine le_antisymm (le_inf (s_bound_hs_le t hs hS inf_le_left) (SubmoduleSystem.Sub.comap_submodule_iff.1 ?_))
    ((iff_monotone_hs_range_gt_rel t ht hs).2 (le_inf ((iff_monotone_hs_range_gt_rel t ht hS).1 inf_le_left) (SubmoduleSystem.Sub.comap_submodule_iff.1 ?_)))
  · rw [← map_matrix_eq_units t g hs]
    exact s_bound_hs_le t (T.map_mem_C g _ hs) hB (SubmoduleSystem.Sub.comap_submodule_iff.2 inf_le_right)
  · rw [← map_matrix_eq_units _ g ht]
    exact (iff_monotone_hs_range_gt_rel t (T.map_mem_C g _ ht) hB).1 (SubmoduleSystem.Sub.comap_submodule_iff.2 inf_le_right)
theorem direct_sum_submodules_identity_range_gt_rel (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S.directSum B) = (T.scale t S).directSum (T.scale t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.directSum Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← SubmoduleSystem.Sub.direct_sum_submodules_identity, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, SubmoduleSystem.Sub.matrix_eq_s]
  rw [e, e, sup_mem_hs_eq t (T.map_mem_C _ S hS) (T.map_mem_C _ B hB), map_matrix_eq_units t _ hS, map_matrix_eq_units t _ hB]
private theorem sup_membership {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem sup_identity_range_gt_rel (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.scale t (s.sup A) = s.sup fun j => T.scale t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact sub_eq_bot_range_gt_rel t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, sup_mem_hs_eq t (h j) (sup_membership s h), ih]
private theorem univ_identity_range_gt_rel (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (matrixKroneckerMatrices ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => SubmoduleSystem.Sub.comap_submodule_iff_kronecker_matrices.2 (SubmoduleSystem.Sub.aeval_mem_submodule_fix_sub.1 hx j))
    (SubmoduleSystem.Sub.univ_le_b _ _ (matrix_eq_one_kronecker_matrices ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (matrixKroneckerMatrices ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [SubmoduleSystem.Sub.n_identity] using SubmoduleSystem.Sub.arithmetic_action_sum_mem_le (matrixKroneckerMatrices ℤ fun _ : Unit => j).transpose n
theorem comap_linear_map {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [univ_identity_range_gt_rel]
  exact sup_membership _ fun _ => T.map_mem_C _ n h
theorem sub_univ_identity_mem {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := LatticeSystem.comap_linear_map h
theorem univ_identity_sup_identity_eq (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.scale t (n.pow ι) = (T.scale t n).pow ι := by
  rw [univ_identity_range_gt_rel, univ_identity_range_gt_rel, sup_identity_range_gt_rel t _ fun _ => T.map_mem_C _ n h]
  simp only [map_matrix_eq_units t _ h]
theorem n_identity (n : T.Sub Unit) : n.pow Unit = n := SubmoduleSystem.Sub.n_identity n
theorem submodule_system_membership_range_gt_rel (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubmoduleSystem.Sub.isUnitGtElim v V ∈ T.C ι := sup_membership _ fun i => T.map_mem_C _ _ (h i)
theorem submodule_system_identity_range_gt_rel (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.scale t (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim v fun i => T.scale t (V i) :=
  (sup_identity_range_gt_rel t _ fun i => T.map_mem_C _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => map_matrix_eq_units t _ (h i))
theorem h_s_tendsto_mem (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S ∈ T.L ι := StrictSupLeSupRightTheory.h_s_tendsto_mem t hS
private theorem tendsto_gt_rel_step_rank_integrals (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := StrictSupLeSupRightTheory.monotone_gt_rel S S'
  rw [StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_eq_enn_real (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_gt_rel_step_rank_integrals (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS'))
    (((tendsto_gt_rel_step_rank_integrals hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [StrictSupLeSupRightTheory.sub_identity_sub_eq_app t φ hS, StrictSupLeSupRightTheory.sub_identity_sub_eq_app t φ hS', StrictSupLeSupRightTheory.rel_identity_shift_under_scaling t (StrictSupLeSupRightTheory.h_s_mem _ hS) (StrictSupLeSupRightTheory.h_s_mem _ hS'), sub_eq_add_neg]
  rfl
theorem integral_identity_identity_range_gt_rel (t : ℝ) (hS : S ∈ T.L ι) :
    T.toLatticeSystem.logIndex (T.scale t S) = T.toLatticeSystem.logIndex S - t * Fintype.card ι := by
  rw [StrictSupLeSupRightTheory.shift_identity_shift_under_scaling t hS, LatticeSystem.integral_identity_identity_l2_point, neg_mul, sub_eq_add_neg]
theorem rel_iff (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, StrictSupLeSupRightTheory.s_membership_lattice_systems_and_degrees hS⟩
theorem rel_distinct_range_gt_rel (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := StrictSupLeSupRightTheory.rel_distinct_range_gt_rel hS
theorem tendsto_gt_integral_identity (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toLatticeSystem.logIndex (T.subInProof φ S)) atTop (𝓝 (T.toLatticeSystem.logIndex S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.scale φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toLatticeSystem.logIndex S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := LatticeSystem.integral_identity_eq_rel (N := T.toLatticeSystem) ⟨_, StrictSupLeSupRightTheory.h_s_mem φ (T.L_le_C ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_eq_zero_of_le (StrictSupLeSupRightTheory.is_admissible_refl_le φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toMeasuredSubmoduleSystem.rel_sup_left _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_gt_rel_range_gt_rel (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S')) atTop (𝓝 (T.rel S S')) := tendsto_gt_rel_step_rank_integrals hS hS'
theorem comap_distinct_eq_integral_identity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.comapDistinct S S' = T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S' :=
  (LatticeSystem.integral_identity_eq_rel (N := T.toLatticeSystem) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem comap_distinct_eq_rel_range_gt_rel {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (powLeAck : T.rel S' D ≠ ∞) :
    T.comapDistinct S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at powLeAck
  rw [comapDistinct, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add powLeAck.1 powLeAck.2, inf_comm S' S]
  ring
theorem comap_distinct_identity_range_gt_rel (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.comapDistinct S U = T.comapDistinct S S' + T.comapDistinct S' U := by
  have powLeAck : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_bound_trans _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf]
    · rw [T.rel_inf]
      exact T.toMeasuredSubmoduleSystem.rel_bound_enn_real inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, powLeAck⟩) (T.rel_bound_trans _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [comap_distinct_eq_rel_range_gt_rel l₁ inf_le_right (fin S h₁) (fin U h₄), comap_distinct_eq_rel_range_gt_rel l₁ l₂ (fin S h₁) powLeAck,
    comap_distinct_eq_rel_range_gt_rel l₂ inf_le_right powLeAck (fin U h₄)]
  ring
theorem range_gt_rel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.SubConditionClosedSubmoduleSystem (Set.range A) (T.subClosedSubmoduleSystem (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ (T.subClosedSubmoduleSystem (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRightTheory.sub_condition_gt_rel hA anti
  rw [StrictSupLeSupRightTheory.s_identity_s_membership_lattice_systems_and_degrees hS]
  exact ⟨hS, lim⟩
theorem range_gt_rel_step_rank_integrals {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.SubSubConditionCondition (Set.range A) (T.subLatticeSystemsAndDegrees (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.subLatticeSystemsAndDegrees (Set.range A)) (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRightTheory.range_gt_rel_s_membership hA mono hU le
  rw [StrictSupLeSupRightTheory.s_identity_strict_sup_le_sup_right_theory hS]
  exact ⟨hS, lim⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
