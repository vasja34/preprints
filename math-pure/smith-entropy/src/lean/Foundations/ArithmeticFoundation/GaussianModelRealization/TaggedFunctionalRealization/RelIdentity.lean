-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub EMetricSpaceEqOfEdistEqZeroTheory PreorderSubMonotoneTagData
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'}
  {ι infinitePlaceInProof : Type} [Fintype ι] [Fintype infinitePlaceInProof] {b₀ : infinitePlaceInProof → R}

private def subRelIdentity (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | SubMatrixLowRelEqCases ρ ρ' b₀ p.1 p.2}

private theorem closure_membership_rel_identity {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_gt_rel_identity (L : M.toSubmoduleSystem.Sub κ) :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1.map t ⊔ L :=
  continuous_gt_tagged_functional_realization fun _ _ _ _ => le_add_right ((M.rel_le_enn_real _ _ _).trans (M.rel_bound_finite_mass_submodule_system t _ _))
private theorem continuous_gt_comap_submodule : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => p.1 ⊓ p.2.comap t :=
  continuous_gt_tagged_functional_realization fun _ _ _ _ => (M.rel_bound_tagged_functional_realization _ _ _ _).trans (add_le_add le_rfl (M.rel_bound_rel_identity t _ _))
end ops

private theorem x_mem_algebraic_independent {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (subRelIdentity ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (SubMatrixLowRelEqCases.mk (.mk a b q p) m)
  | sup _ _ hIhy ihBImpl =>
    exact closure_membership_rel_identity (· ⊔ ·) (· ⊔ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuous_gt_continuous EMetricSpaceEqOfEdistEqZeroTheory.continuous_gt_continuous
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.submodule_eq_top h h'
  | inf _ _ hIhy ihBImpl =>
    exact closure_membership_rel_identity (· ⊓ ·) (· ⊓ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuous_gt_inst_complete_space_sub EMetricSpaceEqOfEdistEqZeroTheory.continuous_gt_inst_complete_space_sub
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.degree_of_le_n h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact closure_membership_rel_identity (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_gt_rel_identity t ((ρ.low b₀).pow κ))
      (continuous_gt_rel_identity t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => SubMatrixLowRelEqCases.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ hIhy ihBImpl =>
    exact closure_membership_rel_identity (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.comap t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.comap t) (continuous_gt_comap_submodule t) (continuous_gt_comap_submodule t)
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.comap_submodule t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((filter_iff.2 lim).prodMk_nhds (filter_iff.2 lim')) (.of_forall ih)

theorem rel_identity_inf_mono_preorder_theory {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') (hB : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_gt_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_gt_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (subRelIdentity ρ ρ' b₀ ι ×ˢ subRelIdentity ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨x_mem_algebraic_independent hA, x_mem_algebraic_independent hB⟩
  refine closed.closure_subset_iff.2 ?_ mem
  intro x h
  exact SubMatrixLowRelEqCases.ideal_identity_reindex hN h.1 h.2

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
