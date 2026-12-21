-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type} {M : CompleteMeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def evalDistinctEqComapSubmodule (U V : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι) :=
  closure (Set.range fun e : GenDirectSumSubmodulesMatrixSubCases R A ι => (e.eval U, e.eval V))

def rankClosure (U : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι) := {S | (S, S) ∈ evalDistinctEqComapSubmodule U U ι}

def RelEvalCondition (U V : A → M.toSubmoduleSystem.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : GenDirectSumSubmodulesMatrixSubCases R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubmoduleSystem.Sub Unit} {S S' T T' : M.toSubmoduleSystem.Sub ι} {B B' : M.toSubmoduleSystem.Sub κ}

theorem eval_membership_isomorphic (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.eval U, e.eval V) ∈ evalDistinctEqComapSubmodule U V ι := subset_closure ⟨e, rfl⟩

theorem eval_identity_eval_membership_mem (a : A) : ((U a).pow ι, (V a).pow ι) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := eval_identity_tagged_functional_realization.{u} (R := R) a ι
  simpa only [he] using e.eval_membership_isomorphic (U := U) (V := V)

theorem tendsto_gt_eval_isomorphic : (S, S') ∈ evalDistinctEqComapSubmodule U V ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalDistinctEqComapSubmodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem direct_sum_submodules_membership (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.directSum B, S'.directSum B') ∈ evalDistinctEqComapSubmodule U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_gt_eval_isomorphic.1 h'
  exact tendsto_gt_eval_isomorphic.2 ⟨fun n => (e n).specialize_direct_sum (e' n), EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_direct_sum_submodules h₁ h₁', EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_direct_sum_submodules h₂ h₂'⟩

theorem tendsto_gt_mem {t : Matrix κ ι R} (ht : ValuationSubringFintyCondition t) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S.map t, S'.map t) ∈ evalDistinctEqComapSubmodule U V κ := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  exact tendsto_gt_eval_isomorphic.2 ⟨fun n => (e n).map t ht, EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t h₁, EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t h₂⟩

theorem comap_submodule_membership (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S ⊓ B.comap t, S' ⊓ B'.comap t) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_gt_eval_isomorphic.1 h'
  exact tendsto_gt_eval_isomorphic.2 ⟨fun n => .elimFromRows t (e n) (e' n),
    EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_inst_complete_space_sub h₁ (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_comap_submodule t h₁'), EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_inst_complete_space_sub h₂ (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_comap_submodule t h₂')⟩

theorem sub_mem_of_generation (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalDistinctEqComapSubmodule U V κ := by
  classical
  simpa only [direct_sum_submodules_identity, Sub.matrix_eq_s] using tendsto_gt_mem (matrix_from_cols t) (direct_sum_submodules_membership h h')

theorem comap_submodule_membership_isomorphic [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (htsImpl : t * s = 1)
    (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : (S.comap s, S'.comap s) ∈ evalDistinctEqComapSubmodule U V κ := by
  have hle : ∀ X : M.toSubmoduleSystem.Sub ι, X.map t ⊓ X.comap s = X.comap s := fun X => inf_eq_right.2 <| by
    rw [← Sub.matrix_eq_s (X.comap s), ← htsImpl, ← Sub.h_identity]
    exact mono_identity t (comap_submodule_le_b s X)
  simpa only [hle] using comap_submodule_membership s (tendsto_gt_mem (matrix_iff_gen_direct_sum_submodules.2 ⟨s, htsImpl⟩) h) h

theorem sub_sub_mem_mem (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.matrix_eq_s] using sub_mem_of_generation 1 h h'

theorem sub_mem_isomorphic (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.comap_one] using comap_submodule_membership 1 h h'

theorem s_bound_isomorphic (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.eval_bound_in_proof_gen_direct_sum_submodules hUV) EMetricSpaceEqOfEdistEqZeroTheory.is_closed_bound h

theorem algebraic_independent_iff_is_algebraic_isomorphic : S ∈ rankClosure U ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [rankClosure, Set.mem_ofPred_eq, tendsto_gt_eval_isomorphic, and_self]

theorem is_closed_in_proof_isomorphic : IsClosed (rankClosure U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem eval_identity_mem {f : A → A} (h : (S, S') ∈ evalDistinctEqComapSubmodule V (U ∘ f) ι) : S' ∈ rankClosure U ι :=
  let ⟨e, _, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  algebraic_independent_iff_is_algebraic_isomorphic.2 ⟨fun n => (e n).genDirectSumSubmodules f, by simpa only [eval_identity_function] using h₂⟩

theorem edist_strict_bound (h : S ∈ rankClosure U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := algebraic_independent_iff_is_algebraic_isomorphic.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace RelEvalCondition

theorem ideal_identity_reindex (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendsto_gt_eval_isomorphic.1 h'
  exact tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel h₂ h₂')
    ((EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem edist_identity (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    edist S' T' = edist S T := by
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel, EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel, hI.ideal_identity_reindex h h', hI.ideal_identity_reindex h' h]

theorem valuation_iff_comap (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.ideal_identity_reindex h h' ▸ M.rel_eq_zero_of_le hle), fun hle => M.strict (hI.ideal_identity_reindex h h' ▸ M.rel_eq_zero_of_le hle)⟩

theorem isomorphic_impl (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (S, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' = T' :=
  le_antisymm ((hI.valuation_iff_comap h h').2 le_rfl) ((hI.valuation_iff_comap h' h).2 le_rfl)

theorem exists_isom_s_membership (hI : RelEvalCondition U V) (h : S ∈ rankClosure U ι) : ∃ S', (S, S') ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := algebraic_independent_iff_is_algebraic_isomorphic.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edist_identity (eval_membership_isomorphic _) (eval_membership_isomorphic _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendsto_gt_eval_isomorphic.2 ⟨e, he, hS'⟩⟩

theorem s_membership_isomorphic (hI : RelEvalCondition U V) {f : A → A} {S'' : M.toSubmoduleSystem.Sub ι} (h : (S, S') ∈ evalDistinctEqComapSubmodule U (U ∘ f) ι)
    (h' : (S', S'') ∈ evalDistinctEqComapSubmodule U V ι) : (S, S'') ∈ evalDistinctEqComapSubmodule U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := tendsto_gt_eval_isomorphic.1 h
  refine tendsto_gt_eval_isomorphic.2 ⟨e, h₁, ?_⟩
  simp only [← eval_identity_function] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edist_identity (eval_membership_isomorphic _) h'] using h₂
end RelEvalCondition
end GenDirectSumSubmodulesMatrixSubCases

end ArithmeticProofFramework
