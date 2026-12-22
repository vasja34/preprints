-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.DetGtFromBlocks
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory

variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) (hp : ValuationBoundCondition PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem norm_identity_partition_path {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (β : ℝ) : R.T.IsPure (R.mvPolynomialEqLam x β) :=
  (R.norm_identity_partition_path aeval_iff_imp_map (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp hx β).1

theorem submodule_system_bound_aeval_eq_range (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ) :
    SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ∈ R.T.C ρ ∧
      SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨ClosedSubmoduleSystem.submodule_system_membership_range_gt_rel v fun i => (norm_identity_partition_path Z hℓ R hp (hx i) _).1,
    sup_le_le v fun i => (norm_identity_partition_path Z hℓ R hp (hx i) _).2.1.trans (SubmoduleSystem.Sub.n_identity _).le⟩

theorem inr_bound_identity_aeval_eq_range [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∫ b, (R.T.localRank (R.T.pureHull (R.subSubUZero s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, normLeEval⟩ := R.integrable_pos aeval_iff_imp_map (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
    fun hξ => ⟨fun i => aeval_iff_imp_map.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => submodule_system_bound_aeval_eq_range Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (normLeEval _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => a_le_b_lim_const_add_le fun ξ hξ =>
        (normLeEval _ ξ (pos n) hξ).2.1.trans ((Z.model.primeDefectAxioms.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotone_on_gt_ioi (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((ClosedSubmoduleSystem.inr_bound_bound (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := matrix_le_lam s.v
    refine a_le_b_lim_const_add_le (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (normLeEval 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_le_c_det_gt_from_blocks Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def inrBoundSubmoduleSystem (t : ℝ) : ℝ := R.T.localRank (R.T.pureHull (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def stepFromColsIntervalIntegrableConst (t : ℝ) : ℝ := FiniteMassSubmoduleSystem.rank (M := Z.M) (SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitone_in_proof_aeval_eq_range : Antitone (inrBoundSubmoduleSystem Z R v x b) := fun _ _ h =>
  inr_bound_bound_inr_bound_le_sum (submodule_system_bound_aeval_eq_range Z hℓ R hp v hx _).1 (submodule_system_bound_aeval_eq_range Z hℓ R hp v hx _).1 (submodule_system_bound_aeval_eq_range Z hℓ R hp v hx _).2
    (i_sup_mono_le v fun i => R.antitone_in_proof_antitone_scaling aeval_iff_imp_map (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem antitone_step : Antitone (stepFromColsIntervalIntegrableConst Z v x b) := fun _ _ h =>
  FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (i_sup_mono_le _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem sub_le_norm_aeval_eq_range {ε : ℝ} (hε : 0 < ε) : inrBoundSubmoduleSystem Z R v x b (-ε) - inrBoundSubmoduleSystem Z R v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  have hf := Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ
  refine (inr_bound_le_sum v (fun i => norm_identity_partition_path Z hℓ R hp (hx i) _) (fun i => norm_identity_partition_path Z hℓ R hp (hx i) _)
    fun i => R.antitone_in_proof_antitone_scaling aeval_iff_imp_map hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.norm_identity_partition_path aeval_iff_imp_map hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem step_le_norm {ε : ℝ} (hε : 0 < ε) : stepFromColsIntervalIntegrableConst Z v x b (-ε) - stepFromColsIntervalIntegrableConst Z v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  refine (e_nn_real_to_real_sum _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.step_eq_norm aeval_iff_imp_map Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def aevalEqRange (δ : ℝ) : FilteredColumnSystem MixedAlphabetIndex ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PartitionPath.zero, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem is_admissible_in_proof_aeval_eq_range (δ : ℝ) : (aevalEqRange v x b δ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
  ⟨by rintro (i | j); exacts [hx i, aeval_iff_imp_map.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem inr_bound_eq_card_aeval_eq_range (δ t : ℝ) : R.T.localRank (R.T.pureHull (R.subSubUZero (aevalEqRange v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else inrBoundSubmoduleSystem Z R v x b t := by
  rw [ClosedSubUZeroData.subSubUZero, aevalEqRange, matrix_eq_inl_inr_bound_le_sum v fun _ => R.aeval_iff_eq_bot_antitone_scaling aeval_iff_imp_map (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (submodule_system_bound_aeval_eq_range Z hℓ R hp v hx _).2, inr_bound_eq_card]
  · rw [SubmoduleSystem.Sub.sub_eq_bot_exacts, sup_bot_eq, inrBoundSubmoduleSystem]

omit hℓ hp hx in
theorem step_card_eq_card (δ t : ℝ) : stepCard (aevalEqRange v x b δ).v (fun i => Z.F ((aevalEqRange v x b δ).x i)) (aevalEqRange v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else stepFromColsIntervalIntegrableConst Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : intMatrixCast ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (intMatrixCast ℚ v) 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [stepCard, submodule_system_identity_gaussian_real_sub, aevalEqRange, e, matrix_eq_inl_inr_bound_le_sum (V := (Z.F PartitionPath.zero).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, L2Filtration.step_eq_bot]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [SubmoduleSystem.Sub.sub_eq_top_left, sup_top_eq, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Z.rep.mass, mul_one]
  · rw [SubmoduleSystem.Sub.sub_eq_bot_exacts, sup_bot_eq, stepFromColsIntervalIntegrableConst]

theorem integral_eq_step {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, inrBoundSubmoduleSystem Z R v x b r = ∫ r in s..t, stepFromColsIntervalIntegrableConst Z v x b r := by
  refine integral_identity_lim_const_add_le (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (antitone_in_proof_aeval_eq_range Z hℓ R hp v hx b) (antitone_step Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [inr_bound_eq_card_aeval_eq_range Z hℓ R hp v hx] using
      (R.integrable_pos aeval_iff_imp_map (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp _ (is_admissible_in_proof_aeval_eq_range v hx b δ)).1
  · simp only [← step_card_eq_card]
    exact integrable_in_proof_integral_congr_ae_of_forall_eq Z.rep.mass (is_admissible_in_proof_aeval_eq_range v hx b δ).2 _ _
  · simp only [← step_card_eq_card, ← inr_bound_eq_card_aeval_eq_range Z hℓ R hp v hx]
    rw [inr_bound_identity_aeval_eq_range Z hℓ R hp (is_admissible_in_proof_aeval_eq_range v hx b δ), ← Z.rep.deg _ (is_admissible_in_proof_aeval_eq_range v hx b δ), dite_eq_left_of_fintype_gt, jd]
end Cut

theorem step_identity_aeval_eq_range : inrBoundSubmoduleSystem Z R v x b 0 = stepFromColsIntervalIntegrableConst Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_gt_sub (x i).norm (b i)).sub_const (gaussianRealReal (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (lim_const_add_le (antitone_in_proof_aeval_eq_range Z hℓ R hp v hx b) (antitone_step Z v b)
      (integral_eq_step Z hℓ R hp v hx b) tail fun _ => step_le_norm Z v hx b)
    (lim_const_add_le (antitone_step Z v b) (antitone_in_proof_aeval_eq_range Z hℓ R hp v hx b)
      (fun h => (integral_eq_step Z hℓ R hp v hx b h).symm) tail fun _ => sub_le_norm_aeval_eq_range Z hℓ R hp v hx b)

end ArithmeticProofFramework.AntitoneIoiTheory
