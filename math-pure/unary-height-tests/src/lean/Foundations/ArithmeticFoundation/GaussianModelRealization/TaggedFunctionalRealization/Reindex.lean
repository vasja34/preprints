-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ReindexedSubmatrices
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.OrderIsoSub
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelIdentity
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ReadGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

namespace PreorderMatrixColTagData
variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem reindex_impl (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := InfMonoPreorderTheory.reindex_impl r b a m e f
theorem ack_membership_bound (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.ackMembership (b k) (a i) := InfMonoPreorderTheory.ack_membership_bound r b a m
theorem exists_tendsto_filter {S : Type} (𝒰 : Ultrafilter S) (r : S → PreorderMatrixColTagData C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).ackMembership b a ≤ B) :
    ∃ r' : PreorderMatrixColTagData C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := InfMonoPreorderTheory.exists_tendsto_filter 𝒰 r h
end PreorderMatrixColTagData

theorem PreorderMatrixColTagData.LocSubmoduleConditionScalarSubmoduleMaps.matrix_general_linear_group {C R : Type} {r : CardMonoCondition C R} (h : r.LocSubmoduleConditionScalarSubmoduleMaps) : r.matrixGeneralLinearGroup.LocSubmoduleConditionScalarSubmoduleMaps := by
  have tag_neg_add_eq : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.existsCharZeroIsAlgClosed ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.existsCharZeroIsAlgClosed ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.tag_identity, r.tag_identity, tag_neg_add_eq, h.row, neg_neg]
  · rw [r.tag_identity, r.tag_identity, tag_neg_add_eq, h.col]

section len
variable (M : CompleteMeasuredSubmoduleSystem.{0} ℚ) {ι : Type} [Fintype ι]

structure SubReadSurjReadData (A B : M.toSubmoduleSystem.Sub Unit) where
  N : FiniteMassSubmoduleSystem.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toSubmoduleSystem.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel_identity_le_length_append_of_length_eq_zero : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  hReadEqTop : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  hReadEqBot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  hTBound : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  read_identity : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrixSubReindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrixSubTaggedFunctionalRealization : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toSubmoduleSystem.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap t) = (read κ T).comap t

open InfMonoPreorderTheory in
theorem prime_le_icc (A B : M.toSubmoduleSystem.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (SubReadSurjReadData M A B) :=
  ⟨{ N := M.sNeMass A B h hfin
     read ι _ := sub_is_saturated h hfin ι
     surj _ _ S := ⟨aevalEqZeroIccSub S, le_iff_le_lift_identity_le_icc_sub S, le_iff_le_lift_identity_le S, t_identity_order_iso_sub S⟩
     rel_identity_le_length_append_of_length_eq_zero _ _ S T hS hS' hT hT' := by rw [rel_identity_order_iso_sub, s_identity_order_iso_sub hS hS', s_identity_order_iso_sub hT hT']
     hReadEqTop _ _ := t_identity_finite_mass_systems sub_eq_cast_succ
     hReadEqBot _ _ := t_identity_finite_mass_systems above_eq_low
     hTBound _ _ S T hS hS' hT hT' := t_identity_finite_mass_systems (by rw [above_identity, s_identity_order_iso_sub hS hS', s_identity_order_iso_sub hT hT'])
     read_identity _ _ S T hS hS' hT hT' := t_identity_finite_mass_systems (by rw [above_identity_icc_sub, s_identity_order_iso_sub hS hS', s_identity_order_iso_sub hT hT'])
     matrixSubReindex t S hS hS' := t_identity_finite_mass_systems (by rw [sub_identity_icc_sub, s_identity_order_iso_sub hS hS'])
     matrixSubTaggedFunctionalRealization t T hT hT' := t_identity_finite_mass_systems (by rw [comap_identity_to_fun_map_add, s_identity_order_iso_sub hT hT', inf_comm]) }⟩
end len

namespace PreorderSubMonotoneTagData
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r)
  {ι κ μ ν infinitePlaceInProof : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infinitePlaceInProof]

theorem rel_eq_enn_real_high (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.matrixConvexHullPerimeters b a) :=
  (InfMonoPreorderTheory.rel_eq_enn_real_high ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem rel_eq_enn_real_reindex (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.ackMembership b a) :=
  (InfMonoPreorderTheory.rel_eq_enn_real_reindex ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem SubInfinitePlaceBasicTagCases.ideal_identity_reindex {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {b₀ : infinitePlaceInProof → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') (hB : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  InfMonoPreorderTheory.rel_identity_inf_mono_preorder_theory hN hA hB
end PreorderSubMonotoneTagData

namespace PreorderSubMonotoneTagData
variable {C R : Type} {r r' : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem low_bound_reindex {u u₀ : C} (h : r.TagMatrixCondition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := InfMonoPreorderTheory.low_bound_reindex ρ h c b
theorem tag_is_glb_le {τ t₀ : R} (h : r.TagMatrixConditionTagPreorder τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := InfMonoPreorderTheory.tag_is_glb_le ρ h c a
theorem is_glb_eq_mul (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.is_glb_eq_mul ρ k₀ γ c b
theorem rel_bound_reindex (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε := InfMonoPreorderTheory.rel_bound_reindex ρ k₀ γ c b hε
theorem univ_in_proof_reindex (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.aevalEqRange k₀ γ c b ≤ ρ.aevalEqRange k₀ γ c' b' := InfMonoPreorderTheory.univ_in_proof_reindex ρ k₀ γ hc hb
theorem is_glb_identity (h : r.LocSubmoduleConditionScalarSubmoduleMaps) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.aevalEqRange k₀ γ c b'} (ρ.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.is_glb_identity ρ k₀ γ c b h
theorem read_gt (ρ' : PreorderSubMonotoneTagData r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aevalEqRange k₀ γ c b) (ρ'.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.read_gt ρ k₀ γ c b ρ'
end PreorderSubMonotoneTagData
end ArithmeticProofFramework.FlatRealization
