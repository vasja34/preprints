-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IsHomogeneousSubalgebraCondition
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open PartitionPath

variable {ρ κ ρ' κ' : Type}

def pullLimValid (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) : FilteredColumnSystem BinaryIndex ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem pull_is_admissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (k : ℕ) :
    (pullLimValid k s).IsAdmissible PartitionPath.IsNonnegativeFiltration :=
  ⟨fun i => pull_in_proof_is_homogeneous_subalgebra_condition (h.1 i) k, h.2⟩

theorem pull_identity_lim_valid (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    pullLimValid k (s.blockUpperTriangular u s') = (pullLimValid k s).blockUpperTriangular u (pullLimValid k s') := by
  simp only [FilteredColumnSystem.blockUpperTriangular, pullLimValid, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : GaussianSeedModel BinaryIndex}
  {f : ColumnFunctional BinaryIndex} {f' : ColumnFunctional MixedAlphabetIndex}

theorem dist_bound_lim_valid (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {x x' : κ → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) (hx' : ∀ i, (x' i).IsNonnegativeFiltration) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have mulMemOfReal : ∀ {x x' : κ → PartitionPath BinaryIndex}, (∀ i, (x i).IsNonnegativeFiltration) → (∀ i, (x' i).IsNonnegativeFiltration) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.coord_le_with_zero le_top_imp_map m.uniform_mordell_count_sharp_iff_root ⟨v, _, β⟩ _ ⟨hx, hvImpl⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.sub_le_norm le_top_imp_map m.uniform_mordell_count_sharp_iff_root (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨mulMemOfReal hx hx', by simpa only [dist_comm] using mulMemOfReal hx' hx⟩

structure TendstoIsAdmissibleTendstoLimData (f : ColumnFunctional BinaryIndex) (f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsNonnegativeFiltration →
    Tendsto (fun k => f (pullLimValid k s)) atTop (𝓝 (f' s))

def limitingFunctional (f : ColumnFunctional BinaryIndex) : ColumnFunctional MixedAlphabetIndex := fun s => limUnder atTop fun k => f (pullLimValid k s)

theorem tendsto_cauchy_seq (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : TendstoIsAdmissibleTendstoLimData f (limitingFunctional f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => dist_bound_lim_valid hf hs.2 (pull_is_admissible hs p.1).1 (pull_is_admissible hs p.2).1 s.β) ?_))
    simpa [pullLimValid] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchy_seq_gt_pull (hs.1 i))

theorem tendsto_tendsto_iff_dist_tendsto_zero (m : GaussianSeedModel BinaryIndex) : TendstoIsAdmissibleTendstoLimData (integratedColumnRank m.F) (integratedColumnRank (limitingFiltration m)) where
  tendsto s hs := by
    simp only [dite_eq_left_of_fintype_gt]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => sub_le_dist_step_rank_integrals m.mass hs.2 _ _ s.β) ?_)
    simpa [pullLimValid] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_gt_pull m (hs.1 i))

namespace TendstoIsAdmissibleTendstoLimData
variable (lim : TendstoIsAdmissibleTendstoLimData f f')
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullLimValid k s) = f (pullLimValid k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullLimValid k s) ≤ f (pullLimValid k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (g : Equiv.Perm (SampleSpace MixedAlphabetIndex))
    (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨h, supportEqAlgebraMap, approx⟩ := equiv_gt_pull m hs.1 hg
  have valid : (s.mapLabels (PartitionPath.move g)).IsAdmissible PartitionPath.IsNonnegativeFiltration := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => dist_bound_lim_valid hf hs.2 (pull_is_admissible valid k).1
      (fun i => le_top_imp_map.move (pull_in_proof_is_homogeneous_subalgebra_condition (hs.1 i) k) (supportEqAlgebraMap k)) s.β) ?_)).congr
    fun k => hf.b_gt.move _ (h k) (pull_is_admissible hs k) (supportEqAlgebraMap k)) (lim.tendsto s hs)
  simpa [pullLimValid, FilteredColumnSystem.mapLabels] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_gt_pull m (approx i).chain).dist (approx i).tendsto

theorem b_gt (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.mpr_in_proof hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FilteredColumnSystem.directSum, pull_identity_lim_valid]
    exact hf.b_gt.add _ _ (pull_is_admissible hs k) (pull_is_admissible hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (FilteredColumnSystem.is_admissible_in_proof hx β)).congr fun k =>
    hf.b_gt.diag _ β fun j => pull_in_proof_is_homogeneous_subalgebra_condition (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := lim.le hs' hs fun k =>
    hf.b_gt.mono _ _ p p' q (pull_is_admissible hs k) (pull_is_admissible hs' k) e e' hvImpl fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := lim.le (hs.mpr_in_proof hs') hb fun k => by
    have valid := pull_is_admissible hb k
    rw [pull_identity_lim_valid] at valid
    rw [FilteredColumnSystem.directSum, pull_identity_lim_valid, pull_identity_lim_valid]
    exact hf.b_gt.triangular _ u _ (pull_is_admissible hs k) (pull_is_admissible hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hcovInProof hd :=
    lim.eq ⟨fun i => le_top_imp_map.add (hs.1 i) hx' (on i) hcovInProof hd, hs.2⟩ hs fun k => by
      simpa only [pullLimValid, FilteredColumnSystem.mapLabels, pull_identity_tendsto_gt_dist] using hf.b_gt.context _ _ _ _ (pull_is_admissible hs k)
        (fun i => (pull_submodule_card k (hs.1 i) (on i)).2) (pull_in_proof_is_homogeneous_subalgebra_condition hx' k) (pull_submodule_card k hx' hcovInProof).2 (disjoint_submodule_card k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun i => s.β i + c) hs).congr fun k => hf.b_gt.raise _ c (pull_is_admissible hs k))
    ((lim.tendsto s hs).add_const _)
end TendstoIsAdmissibleTendstoLimData

theorem lim_prime_gt (m : GaussianSeedModel BinaryIndex) : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank (limitingFiltration m)) fun ℓ => limitingFunctional (m.Δ ℓ) :=
  have lim := tendsto_tendsto_iff_dist_tendsto_zero m
  have primeLimValid : ∀ ℓ : ℕ, ℓ.Prime → TendstoIsAdmissibleTendstoLimData (m.Δ ℓ) (limitingFunctional (m.Δ ℓ)) :=
    fun _ hℓ => tendsto_cauchy_seq (m.uniform_mordell_count_sharp_iff_root.let_ib_gt hℓ)
  { columnFunctionalAxioms := fun ℓ hℓ => (primeLimValid ℓ hℓ).b_gt (m.uniform_mordell_count_sharp_iff_root.let_ib_gt hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (primeLimValid ℓ hℓ).eq hs' hs fun k =>
      m.primeDefectAxioms.prime ℓ hℓ _ i (pull_is_admissible hs k) (pull_is_admissible hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((primeLimValid ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.primeDefectAxioms.le ℓ hℓ _ (pull_is_admissible hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, card_bound_card_condition, dimInProof⟩ := sum_bound_step_rank_integrals atTop s.v s.β
        (fun k β => integratedColumnRank m.F (pullLimValid k (s.withShifts β))) (fun β => integratedColumnRank (limitingFiltration m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank m.F (pullLimValid k s) - m.Δ ℓ (pullLimValid k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank (limitingFiltration m) s - limitingFunctional (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeLimValid ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.primeDefectAxioms.star _ (pull_is_admissible hs k) P hP)
      exact ⟨sh, w, share, card_bound_card_condition, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩ }

end ArithmeticProofFramework.CongrDistLimUnderTheory
