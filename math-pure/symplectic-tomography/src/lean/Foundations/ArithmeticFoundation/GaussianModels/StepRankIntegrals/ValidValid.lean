-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath


variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : FilteredColumnSystem N ρ κ) : FilteredColumnSystem N ρ κ := s.mapLabels (lift ϱ I)

theorem inj_eq_true_and_eq (ϱ : ℝ) (s : FilteredColumnSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') :
    up ϱ I (s.blockUpperTriangular u s') = (up ϱ I s).blockUpperTriangular u (up ϱ I s') := by
  simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.mapLabels, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem lift_identity_valid_valid (ϱ : ℝ) (x x' : PartitionPath N) (ϑ : ℝ) :
    up ϱ I (FilteredColumnSystem.twoColumnTest x x' ϑ) = FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite (lift ϱ I)]

theorem subring_in_proof_is_supported_on {s : FilteredColumnSystem N ρ κ} (h : s.IsSupportedOn I) (le : I ⊆ I') : s.IsSupportedOn I' := fun i => (h i).elim_condition_mono_finite le

theorem subring_in_proof_valid_valid {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsSupportedOn I) (h' : s'.IsSupportedOn I) (u : Matrix ρ κ' ℤ) :
    (s.blockUpperTriangular u s').IsSupportedOn I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem exists_elim_inr_subring_valid_valid {x x' : PartitionPath N} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsSupportedOn I := by
  rintro (_ | _)
  exacts [h, h']

theorem is_admissible_in_proof_det_gt_from_blocks {Q : PartitionPath N → Prop} {x x' : PartitionPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q := FilteredColumnSystem.star_identity_is_admissible h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'}

theorem exists_elim_inr_subring (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I := polynomial_ne_num s.x hs.1

theorem exists_subring_valid_valid (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I ∧ s'.IsSupportedOn I :=
  let ⟨I, h⟩ := exists_elim_inr_subring hs
  let ⟨I', h'⟩ := exists_elim_inr_subring hs'
  ⟨I ∪ I', subring_in_proof_is_supported_on h Finset.subset_union_left, subring_in_proof_is_supported_on h' Finset.subset_union_right⟩

theorem linear_independent_gt_field (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration :=
  (eventually_all.2 fun i => (on i).at_top_lift).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : ColumnFunctional N}

theorem union_identity_valid_valid (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) {x' : PartitionPath N} (hcovInProof : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapLabels fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [linear_independent_gt_field hs on, hcovInProof.at_top_lift, eventually_ge_atTop 0] with ϱ valid chain hLamBoundBound
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift hLamBoundBound) chain (hcovInProof.lift hLamBoundBound) hd]
  simp only [FilteredColumnSystem.mapLabels, fun i => lift_identity_partition_paths (on i) hcovInProof hd hLamBoundBound]

theorem at_top_in_proof_valid_valid (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s.IsSupportedOn I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have matrixEqFinitePlace : ∀ {A B : Finset N}, s.IsSupportedOn A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [aeval_iff_eq_x, Finset.union_sdiff_self_eq_union] using!
      union_identity_valid_valid hf hs h (aeval_iff_elim_inr (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [matrixEqFinitePlace (B := I') on, matrixEqFinitePlace (B := I) hcovInProof] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure FilterTendstoIsAdmissibleValidData (l : Filter ℝ) (f f' : ColumnFunctional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
    s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limUnderEpsilon (l : Filter ℝ) (f : ColumnFunctional N) : ColumnFunctional N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.IsSupportedOn) s)

variable {l : Filter ℝ}

theorem tendsto_epsilon_spec (hl : l ≤ atTop) (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
      s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : FilterTendstoIsAdmissibleValidData l f (limUnderEpsilon l f) where
  tendsto hs on :=
    have hEpsilonSpecIdentity := Classical.epsilon_spec (exists_elim_inr_subring hs)
    (tendsto_nhds_limUnder (conv hs hEpsilonSpecIdentity)).congr' (hl (at_top_in_proof_valid_valid hf hs hEpsilonSpecIdentity on))

namespace FilterTendstoIsAdmissibleValidData
variable [l.NeBot] (lim : FilterTendstoIsAdmissibleValidData l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' hcovInProof)

theorem le (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hcovInProof) (hl h)

theorem move (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (s : FilteredColumnSystem N ρ κ) (g : Equiv.Perm (SampleSpace N)) (hs : s.IsAdmissible IsFinitelySupportedFiltration)
    (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨A, supportEqAlgebraMap⟩ := hg
  obtain ⟨B, on⟩ := exists_elim_inr_subring hs
  replace supportEqAlgebraMap := supportEqAlgebraMap.mono (Finset.subset_union_left (s₂ := B))
  replace on := subring_in_proof_is_supported_on on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, supportEqAlgebraMap⟩, hs.2⟩ hs
    (fun i => (on i).move supportEqAlgebraMap.valuation_bound_identity.1 supportEqAlgebraMap.valuation_bound_identity.2) on ((linear_independent_gt_field hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, supportEqAlgebraMap⟩]
  simp only [FilteredColumnSystem.mapLabels, lift_eq_move supportEqAlgebraMap]

theorem b_gt (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) : ColumnFunctionalAxioms IsFinitelySupportedFiltration f' where
  add s s' hs hs' := by
    obtain ⟨I, on, hcovInProof⟩ := exists_subring_valid_valid hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.mpr_in_proof hs') (subring_in_proof_valid_valid on hcovInProof 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' hcovInProof))
    filter_upwards [linear_independent_gt_field hs on, linear_independent_gt_field hs' hcovInProof] with ϱ valid valid'
    rw [FilteredColumnSystem.directSum, inj_eq_true_and_eq]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := FilteredColumnSystem.is_admissible_in_proof hx β
    obtain ⟨I, on⟩ := exists_elim_inr_subring hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((linear_independent_gt_field hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := by
    obtain ⟨I, on, hcovInProof⟩ := exists_subring_valid_valid hs hs'
    refine lim.le hl hs' hs hcovInProof on ?_
    filter_upwards [linear_independent_gt_field hs on, linear_independent_gt_field hs' hcovInProof] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' hvImpl fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := by
    obtain ⟨I, on, hcovInProof⟩ := exists_subring_valid_valid hs hs'
    refine lim.le hl (hs.mpr_in_proof hs') hb (subring_in_proof_valid_valid on hcovInProof 0) (subring_in_proof_valid_valid on hcovInProof u) ?_
    filter_upwards [linear_independent_gt_field hs on, linear_independent_gt_field hs' hcovInProof, linear_independent_gt_field hb (subring_in_proof_valid_valid on hcovInProof u)]
      with ϱ valid valid' block
    rw [inj_eq_true_and_eq] at block
    rw [FilteredColumnSystem.directSum, inj_eq_true_and_eq, inj_eq_true_and_eq]
    exact hf.triangular _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ hcovInProof hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add hcovInProof hd⟩, hs.2⟩ hs (fun i => (on i).add hcovInProof hd) on
      (union_identity_valid_valid hf hs on hcovInProof hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := exists_elim_inr_subring hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.withShifts fun i => s.β i + c) hs on).congr'
      (hl ((linear_independent_gt_field hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem lim_hs_eq [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : FilteredColumnSystem N ρ κ, s.IsAdmissible PartitionPath.IsNonnegativeFiltration → (s.scaleAndShiftColumn i q c).IsAdmissible PartitionPath.IsNonnegativeFiltration → f (s.scaleAndShiftColumn i q c) = f s)
    (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : (s.scaleAndShiftColumn i q c).IsAdmissible IsFinitelySupportedFiltration) : f' (s.scaleAndShiftColumn i q c) = f' s :=
  let ⟨_, on⟩ := exists_elim_inr_subring hs
  lim.eq hl hs' hs on on ((linear_independent_gt_field hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem let_i_in_proof {Δ Δ' : ℕ → ColumnFunctional N} (h : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration f Δ)
    (primeLimValid : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleValidData l (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms IsFinitelySupportedFiltration f' Δ' where
  columnFunctionalAxioms ℓ hℓ := (primeLimValid ℓ hℓ).b_gt hl (h.columnFunctionalAxioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (primeLimValid ℓ hℓ).lim_hs_eq hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := exists_elim_inr_subring hs
    le_of_tendsto_of_tendsto ((primeLimValid ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((linear_independent_gt_field hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := exists_elim_inr_subring hs
    obtain ⟨sh, w, share, card_bound_card_condition, dimInProof⟩ := sum_bound_step_rank_integrals l s.v s.β
      (fun ϱ β => f (up ϱ I (s.withShifts β))) (fun β => f' (s.withShifts β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.withShifts β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((primeLimValid ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((linear_independent_gt_field hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, card_bound_card_condition, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩
end FilterTendstoIsAdmissibleValidData

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
