-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace PosMoveAddData
variable (W : PosMoveAddData) {ρ κ ρ' κ' : Type}

theorem matrix_in_proof_lim_valid {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixBlockCopies x).IsFinitelySupportedFiltration := let ⟨_, h⟩ := h; ⟨_, W.matrix_bi_union h⟩

theorem matrix_is_admissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    (s.mapLabels W.matrixBlockCopies).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun i => W.matrix_in_proof_lim_valid (h.1 i), h.2⟩

theorem matrix_identity_direct_sum (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    (s.blockUpperTriangular u s').mapLabels W.matrixBlockCopies = (s.mapLabels W.matrixBlockCopies).blockUpperTriangular u (s'.mapLabels W.matrixBlockCopies) := by
  simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.mapLabels, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem matrix_identity_lim_valid (x x' : PartitionPath MixedAlphabetIndex) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).mapLabels W.matrixBlockCopies = FilteredColumnSystem.twoColumnTest (W.matrixBlockCopies x) (W.matrixBlockCopies x') ϑ := by
  simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite W.matrixBlockCopies]

theorem eval_iff_eq_matrix (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.evalIff ξ).mapLabels W.matrixBlockCopies = (s.mapLabels W.matrixBlockCopies).evalIff ξ := by
  simp only [FilteredColumnSystem.evalIff, FilteredColumnSystem.mapLabels, W.matrix_identity_block_copies hξ]

theorem move_eq_matrix [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ g', IsRenaming g' ∧
      (s.mapLabels (PartitionPath.move g)).mapLabels W.matrixBlockCopies = (s.mapLabels W.matrixBlockCopies).mapLabels (PartitionPath.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := PartitionPath.polynomial_ne_num s.x hs.1
  obtain ⟨g', hg', e⟩ := W.z_mod_identity_type_perm (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [FilteredColumnSystem.mapLabels, fun i => e _ ((hI' i).elim_condition_mono_finite Finset.subset_union_right)]

theorem matrix_identity_mixed_alphabet_index {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {I I' : Finset MixedAlphabetIndex} {x' : PartitionPath MixedAlphabetIndex} (hs : s.IsSupportedOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    (s.mapLabels fun x => x.add x').mapLabels W.matrixBlockCopies = (s.mapLabels W.matrixBlockCopies).mapLabels fun x => x.add (W.matrixBlockCopies x') := by
  simp only [FilteredColumnSystem.mapLabels, fun i => W.matrix_identity_partition_paths (hs i) hx' hd]
end PosMoveAddData

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath MixedAlphabetIndex → Prop}

private theorem is_admissible_in_proof_lim_valid {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem is_admissible_in_proof {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (FilteredColumnSystem.identitySystem x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure FilterTendstoIsAdmissibleLimData {I : Type*} (l : Filter I) (W : I → PosMoveAddData) (f f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration →
    Tendsto (fun i => f (s.mapLabels (W i).matrixBlockCopies)) l (𝓝 (f' s))

namespace FilterTendstoIsAdmissibleLimData
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → PosMoveAddData} {f f' : ColumnFunctional MixedAlphabetIndex} (lim : FilterTendstoIsAdmissibleLimData l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixBlockCopies) = f (s'.mapLabels (W i).matrixBlockCopies)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixBlockCopies) ≤ f (s'.mapLabels (W i).matrixBlockCopies)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem b_gt (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f) : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (is_admissible_in_proof_lim_valid hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FilteredColumnSystem.directSum, PosMoveAddData.matrix_identity_direct_sum]
    exact h.add _ _ ((W i).matrix_is_admissible hs) ((W i).matrix_is_admissible hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (is_admissible_in_proof hx β)).congr fun i => h.diag _ β fun j => (W i).matrix_in_proof_lim_valid (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).matrix_is_admissible hs) ((W i).matrix_is_admissible hs') e e' hvImpl fun k k' hk =>
      ⟨congrArg (W i).matrixBlockCopies (hq k k' hk).1, (hq k k' hk).2⟩
  triangular s u s' hs hs' hb := lim.le (is_admissible_in_proof_lim_valid hs hs') hb fun i => by
    have valid := (W i).matrix_is_admissible hb
    rw [PosMoveAddData.matrix_identity_direct_sum] at valid
    rw [FilteredColumnSystem.directSum, PosMoveAddData.matrix_identity_direct_sum, PosMoveAddData.matrix_identity_direct_sum]
    exact h.triangular _ u _ ((W i).matrix_is_admissible hs) ((W i).matrix_is_admissible hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).move_eq_matrix hs hg
    rw [e, h.move _ g' ((W i).matrix_is_admissible hs) hg']
  context s A A' x' hs on hx' hcovInProof hd := lim.eq ⟨fun k => ⟨_, (on k).add hcovInProof hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).matrix_identity_mixed_alphabet_index on hcovInProof hd]
    exact h.context _ _ _ _ ((W i).matrix_is_admissible hs) (fun k => (W i).matrix_bi_union (on k)) ((W i).matrix_in_proof_lim_valid hx')
      ((W i).matrix_bi_union hcovInProof) ((W i).disjoint_in_proof_block_copies hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).matrix_is_admissible hs))
    ((lim.tendsto s hs).add_const _)

theorem eval_iff {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : f' (s.evalIff ξ) = ξ * f' s := by
  have valid : (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun k => aeval_iff_imp_map.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).eval_iff_eq_matrix s hξ]
  exact h.scale _ ξ hξ ((W i).matrix_is_admissible hs)

theorem convex_on_gt {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.withShifts _) hs)
    (((lim.tendsto (s.withShifts β) hs).const_smul a).add ((lim.tendsto (s.withShifts β') hs).const_smul b))
    fun i => (h.convex _ ((W i).matrix_is_admissible hs)).2 trivial trivial ha hb hab

theorem let_i_in_proof {Δ Δ' : ℕ → ColumnFunctional MixedAlphabetIndex} (h : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f Δ)
    (primeLimValid : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleLimData l W (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f' Δ' where
  columnFunctionalAxioms ℓ hℓ := (primeLimValid ℓ hℓ).b_gt (h.columnFunctionalAxioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (primeLimValid ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).matrix_is_admissible hs) ((W i).matrix_is_admissible hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((primeLimValid ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).matrix_is_admissible hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, card_bound_card_condition, dimInProof⟩ := sum_bound_step_rank_integrals l s.v s.β
      (fun i β => f ((s.withShifts β).mapLabels (W i).matrixBlockCopies)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapLabels (W i).matrixBlockCopies) - Δ ℓ (s.mapLabels (W i).matrixBlockCopies)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeLimValid ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).matrix_is_admissible hs) P hP)
    exact ⟨sh, w, share, card_bound_card_condition, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩
end FilterTendstoIsAdmissibleLimData

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem matrix_le_c_lim_valid {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∃ C, ∀ W : PosMoveAddData, P.J (s.mapLabels W.matrixBlockCopies) ≤ C := by
  refine ⟨jd s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have eval_bound_in_proof := sub_le_dist_step_rank_integrals P.rep.mass hs.2 (fun i => P.F (W.matrixBlockCopies (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.matrixBlockCopies (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.add_eq_range aeval_iff_imp_map P.model (W.matrix_in_proof_lim_valid (hs.1 i))).2.trans (W.matrix_eq_norm (hs.1 i))
  rw [← P.rep.deg _ (W.matrix_is_admissible hs), dite_eq_left_of_fintype_gt]
  simp only [norm] at eval_bound_in_proof
  exact sub_le_iff_le_add'.1 (le_of_abs_le eval_bound_in_proof)

theorem matrix_le_c_central_limit_models {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ C, ∀ W : PosMoveAddData, |f (s.mapLabels W.matrixBlockCopies)| ≤ C := by
  obtain ⟨C, hC⟩ := P.matrix_le_c_lim_valid hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.b_gt.sum_bound_tendsto_fst_normal _ c (W.matrix_is_admissible hs) hc)
    ((hf.le _ (W.matrix_is_admissible hs)).trans (hC W))⟩

theorem matrix_gt_lim_valid {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → PosMoveAddData) : FilterTendstoIsAdmissibleLimData 𝒰 W f fun s => ultralimit 𝒰 fun i => f (s.mapLabels (W i).matrixBlockCopies) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.matrix_le_c_central_limit_models hf hs
    tendsto_tendsto_gt 𝒰 (.of_forall fun i => hC (W i))
end RepresentedGaussianModel

end ArithmeticProofFramework
