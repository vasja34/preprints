-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Isomorphic
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub GenDirectSumSubmodulesMatrixSubCases

structure SubIsomFinIsomData {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) (A : Type) where
  U : A → M.toSubmoduleSystem.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, RelEvalCondition U (U ∘ σ s)
  hAddIdentityIsomRelIdentity : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  hEqIsomRelIdentity : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  hRelEqENNReal : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace SubIsomFinIsomData
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {A : Type} (X : SubIsomFinIsomData M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toSubmoduleSystem.Sub ι) where
  carrier := rankClosure X.U ι
  supClosed' _ h _ h' := sub_sub_mem_mem h h'
  infClosed' _ h _ h' := sub_mem_isomorphic h h'

def submoduleShift (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).exists_isom_s_membership S.2).choose, eval_identity_mem ((X.isom s).exists_isom_s_membership S.2).choose_spec⟩

theorem submodule_membership_shift (s : ℝ) (S : X.L ι) : (S.1, (X.submoduleShift s S).1) ∈ evalDistinctEqComapSubmodule X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exists_isom_s_membership S.2).choose_spec

theorem submodule_identity_shift {s : ℝ} {S : X.L ι} {S' : M.toSubmoduleSystem.Sub ι} (h : (S.1, S') ∈ evalDistinctEqComapSubmodule X.U (X.U ∘ X.σ s) ι) :
    (X.submoduleShift s S).1 = S' := (X.isom s).isomorphic_impl (X.submodule_membership_shift s S) h

theorem submodule_identity_shift_tagged_functional_realization (s t : ℝ) (S : X.L ι) : X.submoduleShift (s + t) S = X.submoduleShift s (X.submoduleShift t S) := by
  refine Subtype.ext (X.submodule_identity_shift ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.hAddIdentityIsomRelIdentity s t)]
  exact (X.isom s).s_membership_isomorphic (X.submodule_membership_shift t S) (X.submodule_membership_shift s _)

theorem submodule_identity_shift_tagged_functional_realization' (S : X.L ι) : X.submoduleShift 0 S = S := by
  refine Subtype.ext (X.submodule_identity_shift ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.hEqIsomRelIdentity]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.submoduleShift s
  invFun := X.submoduleShift (-s)
  left_inv S := by rw [← submodule_identity_shift_tagged_functional_realization, neg_add_cancel, submodule_identity_shift_tagged_functional_realization']
  right_inv S := by rw [← submodule_identity_shift_tagged_functional_realization, add_neg_cancel, submodule_identity_shift_tagged_functional_realization']
  map_rel_iff' := (X.isom s).valuation_iff_comap (X.submodule_membership_shift s _) (X.submodule_membership_shift s _)

theorem submodule_identity_tagged_functional_realization (s : ℝ) (a : A) :
    (X.submoduleShift s ⟨(X.U a).pow ι, eval_identity_eval_membership_mem a⟩).1 = (X.U (X.σ s a)).pow ι := X.submodule_identity_shift (eval_identity_eval_membership_mem a)

theorem rel_distinct_shift {S : M.toSubmoduleSystem.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := edist_strict_bound hS zero_lt_one
  have heImpl : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval_identity_gen_direct_sum_submodules]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top heImpl (EMetricSpaceEqOfEdistEqZeroTheory.rel_le_edist _ _),
      e.rel_distinct_gen_direct_sum_submodules fun a => (X.fin a).1⟩) (M.rel_bound_trans _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.rel_distinct_gen_direct_sum_submodules fun a => (X.fin a).2,
      ne_top_of_le_ne_top heImpl (EMetricSpaceEqOfEdistEqZeroTheory.rel_le_edist_inst_complete_space_sub _ _)⟩) (M.rel_bound_trans _ _ _)

theorem rel_eq_enn_real_shift {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.rel_eq_card, X.hRelEqENNReal s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def finRelDistinct : LatticeSystem.{u} R where
  toCompleteMeasuredSubmoduleSystem := M
  o := X.U X.o
  L := X.L
  pow_mem _ _ := eval_identity_eval_membership_mem X.o
  fin _ h := X.rel_distinct_shift h
  inf_comap_mem t _ h _ h' := comap_submodule_membership t h h'
  map_sup_mem t _ h _ h' := sub_mem_of_generation t h h'
  map_mem' _ s htsImpl :=
    ⟨fun _ h => tendsto_gt_mem (matrix_iff_gen_direct_sum_submodules.2 ⟨s, htsImpl⟩) h, fun _ h => comap_submodule_membership_isomorphic htsImpl h⟩
  directSum_mem _ h _ h' := direct_sum_submodules_membership h h'
  closed _ _ h hlim := is_closed_in_proof_isomorphic.mem_of_tendsto (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.submodule_identity_shift_tagged_functional_realization s t
  rel_shift_shift s _ _ S T := (X.isom s).ideal_identity_reindex (X.submodule_membership_shift s S) (X.submodule_membership_shift s T)
  pow_le_shift_and_rel_eq s _ _ hs :=
    ⟨s_bound_isomorphic (X.chain s hs) (X.submodule_membership_shift s ⟨_, eval_identity_eval_membership_mem X.o⟩),
      (congrArg (M.rel · _) (X.submodule_identity_tagged_functional_realization s X.o)).trans (X.rel_eq_enn_real_shift hs)⟩
  shift_map_sup s _ _ _ _ t S B := X.submodule_identity_shift (sub_mem_of_generation t (X.submodule_membership_shift s S) (X.submodule_membership_shift s B))
  shift_inf_comap s _ _ _ _ t S B := X.submodule_identity_shift (comap_submodule_membership t (X.submodule_membership_shift s S) (X.submodule_membership_shift s B))
  shift_map_and_comap r _ _ _ _ _ _ s htsImpl S :=
    ⟨X.submodule_identity_shift (tendsto_gt_mem (matrix_iff_gen_direct_sum_submodules.2 ⟨s, htsImpl⟩) (X.submodule_membership_shift r S)),
      X.submodule_identity_shift (comap_submodule_membership_isomorphic htsImpl (X.submodule_membership_shift r S))⟩
  shift_directSum r _ _ _ _ S B := X.submodule_identity_shift (direct_sum_submodules_membership (X.submodule_membership_shift r S) (X.submodule_membership_shift r B))

theorem neg_neg_eq (φ : ℝ) (ι : Type) [Fintype ι] : X.finRelDistinct.subShiftPreorder φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.submodule_identity_tagged_functional_realization (-φ) X.o

theorem gen : X.finRelDistinct.GeneralPositionImpl X.U :=
  ⟨fun a => eval_membership_isomorphic (.gen a), fun _ _ _ hS _ hε => edist_strict_bound hS hε⟩

theorem shift_identity_shift (s : ℝ) (a : A) (h : X.U a ∈ X.finRelDistinct.L Unit) :
    (X.finRelDistinct.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.submodule_identity_shift (eval_membership_isomorphic (.gen a))

theorem tendsto_gt_rel_shift {α : Type} {l : Filter α} {V V' : α → M.toSubmoduleSystem.Sub Unit}
    (h : ∀ a, M.CondSuccCondition l (fun _ => X.U a) V) (h' : ∀ a, M.CondSuccCondition l V' fun _ => X.U a) {S : M.toSubmoduleSystem.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := edist_strict_bound hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval_identity_gen_direct_sum_submodules, add_zero] using Tendsto.add (e.eval_gt_gen_direct_sum_submodules (V := fun x _ => V x) h)
      (e.eval_gt_gen_direct_sum_submodules (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.rel_bound_trans _ _ _) (M.rel_bound_trans _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem pow_dvd_ideal (h : ∀ a, M.CondSuccCondition atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.CondSuccCondition atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.finRelDistinct.LamInProof where
  chain s hs _ _ S := s_bound_isomorphic (X.chain s hs) (X.submodule_membership_shift s S)
  tails S hS := by
    simp only [neg_neg_eq, neg_neg]
    exact X.tendsto_gt_rel_shift h h' hS
end SubIsomFinIsomData

end ArithmeticProofFramework
