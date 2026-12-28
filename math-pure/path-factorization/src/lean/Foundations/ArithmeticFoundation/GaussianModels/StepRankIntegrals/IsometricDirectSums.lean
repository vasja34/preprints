-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Isomorphic

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
open ClosedSubmoduleSystem GenDirectSumSubmodulesMatrixSubCases

variable {T : ClosedSubmoduleSystem} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem isom_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS

theorem sup_assoc_sup_eq_right_eq_isometric_direct_sums {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ (T.subInProof φ' S) = T.subInProof φ S := by
  rw [subInProof, subInProof, subInProof, sup_assoc, sup_eq_right.2 (sub_add_cancel_sub_nonneg_le h h_ss_identity_mem)]

theorem sup_sup_distrib_right_eq (φ : ℝ) (S X : T.Sub ι) : T.subInProof φ (S ⊔ X) = T.subInProof φ S ⊔ T.subInProof φ X := sup_sup_distrib_right _ _ _

theorem monotone_submodule_system_eq (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.subInProof φ (S.map t) = (T.subInProof φ S).map t ⊔ T.scale φ (T.o.pow κ) := by
  have le : (T.scale φ (T.o.pow ι)).map t ≤ T.scale φ (T.o.pow κ) := by
    rw [← map_matrix_eq_units φ t h_ss_identity_mem]
    exact (monotone_in_proof φ (T.map_mem_C t _ h_ss_identity_mem) h_ss_identity_mem).2 (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le t _)
  rw [subInProof, subInProof, SubmoduleSystem.Sub.sub_direct_sum_submodules, sup_assoc, sup_eq_right.2 le]

theorem direct_sum_submodules_identity_isometric_direct_sums (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.subInProof φ (S.directSum B) = (T.subInProof φ S).directSum (T.subInProof φ B) := by
  rw [subInProof, subInProof, subInProof, SubmoduleSystem.Sub.direct_sum_submodules_identity_measured_systems, SubmoduleSystem.Sub.direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_range_gt_rel φ h_ss_identity_mem h_ss_identity_mem]

theorem sub_identity_sub_eq_app (φ t : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ (T.scale t S) = T.scale t (T.subInProof (φ - t) S) := T.scale_sup_scale t φ S hS

theorem s_membership_isometric_direct_sums (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toLatticeSystem.eval_bound_in_proof_eval_eval_bound hU (e n)) (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.1 h)

theorem s_membership_step_rank_integrals (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.L ι) : S ∈ rankClosure (M := T.toCompleteMeasuredSubmoduleSystem) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine algebraic_independent_iff_is_algebraic_isomorphic.2 ⟨e, EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem eval_identity_isometric_direct_sums (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) :
    (e.eval fun a => T.scale t (U a)) = T.scale t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.L_le_C _ (T.toLatticeSystem.eval_bound_in_proof_eval_eval_bound hU e)
  induction e with
  | gen a => rfl
  | specialize_direct_sum e e' ih ih' => rw [eval, eval, ih, ih', direct_sum_submodules_identity_range_gt_rel t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, map_matrix_eq_units t p (mem e)]
  | elimFromRows p e e' ih ih' => rw [eval, eval, ih, ih', comap_submodule_identity_range_gt_rel t p (mem e) (mem e')]

theorem tendsto_gt_eval_isometric_direct_sums (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale t (U a)) atTop (𝓝 (T.scale t S)) := by
  have hS := T.L_le_C _ (s_membership_isometric_direct_sums hU h)
  refine EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.2 ((EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.1 h).congr fun n => ?_)
  have he := T.L_le_C _ (T.toLatticeSystem.eval_bound_in_proof_eval_eval_bound hU (e n))
  rw [eval_identity_isometric_direct_sums hU, rel_eq_enn_real t he hS, rel_eq_enn_real t hS he]

variable (U V) in
structure SymMapSymSymMapData : Prop where
  gen : T.toLatticeSystem.GeneralPositionImpl U
  mem : ∀ a, V a ∈ T.L Unit
  isom : RelEvalCondition (M := T.toCompleteMeasuredSubmoduleSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.scale t (U a) ∧ V a' = T.scale t (V a)

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem exists_isom_s_membership (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_isom_s_membership (s_membership_step_rank_integrals c.gen hS)
  obtain ⟨e, -, he⟩ := tendsto_gt_eval_isomorphic.1 h
  exact ⟨S', s_membership_isometric_direct_sums c.mem he, h⟩

theorem base_mem_isometric_direct_sums : (T.o.pow ι, T.o.pow ι) ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using eval_identity_eval_membership_mem (M := T.toCompleteMeasuredSubmoduleSystem) (ι := ι) (U := U) (V := V) a

theorem shift_comp_def (t : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.scale t S, T.scale t S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  refine tendsto_gt_eval_isomorphic.2 ⟨fun n => (e n).genDirectSumSubmodules σ, ?_, ?_⟩
  · simpa only [eval_identity_function, Function.comp_def, hU] using tendsto_gt_eval_isometric_direct_sums c.gen.1 t h₁
  · simpa only [eval_identity_function, Function.comp_def, hV] using tendsto_gt_eval_isometric_direct_sums c.mem t h₂

theorem base_mem_step_rank_integrals (φ : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := sub_sub_mem_mem h (c.shift_comp_def φ c.base_mem_isometric_direct_sums)
end SymMapSymSymMapData

variable (U V) in
structure SubInfinitePlaceBasicTagCases (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  subInProof : ∀ φ, (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι

namespace SubInfinitePlaceBasicTagCases

theorem refl_impl (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U U S S :=
  ⟨hS, hS, fun φ => s_membership_step_rank_integrals gen (isom_mem φ hS)⟩

theorem submodule_eq_top (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : SubInfinitePlaceBasicTagCases U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [sup_sup_distrib_right_eq, sup_sup_distrib_right_eq]
    exact sub_sub_mem_mem (h.subInProof φ) (h'.subInProof φ)⟩

theorem specialize_direct_sum (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S.directSum B) (S'.directSum B') :=
  ⟨T.directSum_mem_C _ h.left _ h'.left, T.directSum_mem_C _ h.right _ h'.right, fun φ => by
    rw [direct_sum_submodules_identity_isometric_direct_sums, direct_sum_submodules_identity_isometric_direct_sums]
    exact direct_sum_submodules_membership (h.subInProof φ) (h'.subInProof φ)⟩
end SubInfinitePlaceBasicTagCases

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem h_s_base_mem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    SubInfinitePlaceBasicTagCases U V S S' := ⟨hS, hS', fun φ => c.base_mem_step_rank_integrals φ h⟩

theorem gen_mem (a : A) : SubInfinitePlaceBasicTagCases U V (U a) (V a) :=
  c.h_s_base_mem (T.L_le_C _ (c.gen.1 a)) (T.L_le_C _ (c.mem a)) (eval_membership_isomorphic (.gen a))

theorem subtype_in_proof : SubInfinitePlaceBasicTagCases U V (T.o.pow ι) (T.o.pow ι) := c.h_s_base_mem h_ss_identity_mem h_ss_identity_mem c.base_mem_isometric_direct_sums

theorem exists_mem_hs (hS : S ∈ T.C ι) : ∃ S', SubInfinitePlaceBasicTagCases U V S S' := by
  choose W mem hW using fun n : ℕ => c.exists_isom_s_membership (isom_mem n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.base_mem_step_rank_integrals n (hW (n + 1))
    rw [sup_assoc_sup_eq_right_eq_isometric_direct_sums (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.isomorphic_impl (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.base_mem_step_rank_integrals φ (hW ⌈φ⌉₊)
  rwa [← e, ← subInProof, sup_assoc_sup_eq_right_eq_isometric_direct_sums (Nat.le_ceil φ), sup_assoc_sup_eq_right_eq_isometric_direct_sums (Nat.le_ceil φ)] at h

theorem ideal_identity_reindex (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendsto_gt_rel_range_gt_rel h.right h'.right)
    ((tendsto_gt_rel_range_gt_rel h.left h'.left).congr fun φ => (c.isom.ideal_identity_reindex (h.subInProof φ) (h'.subInProof φ)).symm)

theorem valuation_iff_comap (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.ideal_identity_reindex h h' ▸ T.rel_eq_zero_of_le le), fun le => T.strict (c.ideal_identity_reindex h h' ▸ T.rel_eq_zero_of_le le)⟩

theorem isomorphic_impl (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V S X') : S' = X' :=
  le_antisymm ((c.valuation_iff_comap h h').2 le_rfl) ((c.valuation_iff_comap h' h).2 le_rfl)

theorem base_mem (t : Matrix κ ι ℤ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (S.map t) (S'.map t) :=
  ⟨T.map_mem_C t _ h.left, T.map_mem_C t _ h.right, fun φ => by
    rw [monotone_submodule_system_eq, monotone_submodule_system_eq]
    exact sub_mem_of_generation t (h.subInProof φ) (c.shift_comp_def φ c.base_mem_isometric_direct_sums)⟩

theorem sub_identity_isometric_direct_sums (t : ℝ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (T.scale t S) (T.scale t S') :=
  ⟨T.scale_mem_C t _ h.left, T.scale_mem_C t _ h.right, fun φ => by
    rw [sub_identity_sub_eq_app φ t h.left, sub_identity_sub_eq_app φ t h.right]
    exact c.shift_comp_def t (h.subInProof _)⟩

theorem s_in_proof {f : A → A} {S'' : T.Sub ι} (h : SubInfinitePlaceBasicTagCases U (U ∘ f) S S') (h' : SubInfinitePlaceBasicTagCases U V S' S'') :
    SubInfinitePlaceBasicTagCases U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.s_membership_isomorphic (h.subInProof φ) (h'.subInProof φ)⟩

theorem comap_submodule_isometric_direct_sums (g_eq_inl : ∀ Y' ∈ T.C ι, ∃ Y, SubInfinitePlaceBasicTagCases U V Y Y') (t : Matrix κ ι ℤ) (h : SubInfinitePlaceBasicTagCases U V S S')
    (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S ⊓ B.comap t) (S' ⊓ B'.comap t) := by
  have key : ∀ {Y Y' : T.Sub ι}, SubInfinitePlaceBasicTagCases U V Y Y' → (Y' ≤ S' ⊓ B'.comap t ↔ Y ≤ S ⊓ B.comap t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← SubmoduleSystem.Sub.comap_submodule_iff, ← SubmoduleSystem.Sub.comap_submodule_iff, c.valuation_iff_comap hY h,
      c.valuation_iff_comap (c.base_mem t hY) h']
  obtain ⟨Y, hY⟩ := g_eq_inl _ (T.inf_comap_mem_C t _ h.right _ h'.right)
  obtain ⟨Z', hZImpl⟩ := c.exists_mem_hs (T.inf_comap_mem_C t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.valuation_iff_comap hZImpl hY).1 ((key hZImpl).2 le_rfl))]

open Classical in
def eNNRealIdentity (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_mem_hs h).choose else S

theorem dite_eq_left_isometric_direct_sums (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U V S (c.eNNRealIdentity S) := by
  rw [eNNRealIdentity, dite_eq_left hS]
  exact (c.exists_mem_hs hS).choose_spec

theorem isomorphic_eq (h : SubInfinitePlaceBasicTagCases U V S S') : c.eNNRealIdentity S = S' := c.isomorphic_impl (c.dite_eq_left_isometric_direct_sums h.left) h
end SymMapSymSymMapData

end ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
