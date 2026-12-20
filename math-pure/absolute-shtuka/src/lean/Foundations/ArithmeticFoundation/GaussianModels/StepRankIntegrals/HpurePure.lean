-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Low
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def linearIndependentEqInl (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : FilteredColumnSystem MixedAlphabetIndex ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).dilate ξ) fun _ => PartitionPath.zero, rootInProof n b ξ ϑ⟩

def expExpPosHpurePure (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem value_ne_zero_hpure_pure (t : ℝ) : expExpPosHpurePure t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : PowerInvariantGaussianModel} {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, (x j).IsFinitelySupportedFiltration) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : MatrixSubStepIntervalIntegralData (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hValuePosLimConstAddLe : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem exp_is_admissible (t : ℝ) : (linearIndependentEqInl x b v (Real.exp t) ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := by
  refine ⟨?_, matrix_from_cols_from_cols_interval_integrable_const v⟩
  rintro (j | i)
  · exact aeval_iff_imp_map.scale (hx j) (Real.exp_pos t)
  · exact aeval_iff_imp_map.zero

omit [Fintype ρ] in
include hx in
theorem exp_identity_hpure_pure (t : ℝ) :
    (fun i => Z.F ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i)) = elimIntervalIntegralHanti n (fun j => Z.F (x j)) (expExpPosHpurePure t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.eval_iff_eq_scale_roots aeval_iff_imp_map Z.model (hx j) (value_ne_zero_hpure_pure t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)

def relGrpOverHpurePure (D : Z.LocalImpl ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.specializationData.specialize (S (i + 1)))
    (D.R.T.subInProof ϑ (D.specializationData.specialize (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))

def relHpurePure (D : Z.LocalImpl ℓ) (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.subGrpOver (x j) (b j) t) (D.R.T.subInProof φ (D.R.mvPolynomialEqLam (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_rel (φ : ℝ) : Tendsto (relHpurePure D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.subGrpOver (x j) (b j) t) (D.R.T.subInProof φ (D.R.mvPolynomialEqLam (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (ClosedSubmoduleSystem.range_gt_rel (fun t => (D.R.T.C Unit).inf_mem h_ss_identity_mem (D.R.T.scale_mem_C _ _
      (D.R.T.L_le_C _ (D.R.f_membership_mem (aeval_iff_imp_map.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_in_proof_step_rank_integrals aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_gt_hpure_pure : Tendsto (relGrpOverHpurePure D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.specializationData.specialize (S (i + 1)))
    (D.specializationData.specialize (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (ClosedSubmoduleSystem.tendsto_gt_rel_range_gt_rel (D.specializationData.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.specializationData.pure (S i)).1.1 (scalar_column_image_membership _ h_ss_identity_mem))).congr fun φ => ?_
  rw [ClosedSubmoduleSystem.subInProof, sup_comm]
  exact D.R.T.toMeasuredSubmoduleSystem.rel_identity_trans le_sup_right _

include hx h in
theorem rel_bound_hpure_pure (hValuePosLimConstAddLe : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((isUnitGtElim (linearIndependentEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(linearIndependentEqInl x b v (Real.exp t) ϑ).β i)
        (D.R.U ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.specializationData.specialize (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ) ≤ relHpurePure D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.scale (ϑ * ((i : ℕ) + 1)) (columnImage (fun j => v j i) D.R.T.o) with hY
  have hYSubsetMulAction : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.scale_le _ (by positivity) _ (scalar_column_image_membership _ h_ss_identity_mem)).trans (scalar_column_image_bound _ _)
  have e : (isUnitGtElim (linearIndependentEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(linearIndependentEqInl x b v (Real.exp t) ϑ).β i)
      (D.R.U ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ isUnitGtElim 1 fun j => D.R.subGrpOver (x j) (b j) t := by
    simp only [linearIndependentEqInl, matrix_eq_inl, rootInProof, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have mvPolynomialToXSignType : (isUnitGtElim v fun i : Fin n => D.R.T.scale (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, scalar_column_image_identity_scalar_column_image_le_s _ _ h_ss_identity_mem, isUnitGtElim]
    rw [mvPolynomialToXSignType, sup_comm, sup_inf_assoc_of_le _ hYSubsetMulAction, matrix_identity_matrix_unfold]
    rfl
  have hTraceIdentity : Y ≤ low (D.specializationData.specialize (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toMeasuredSubmoduleSystem.rel_identity_trans hTraceIdentity]
  refine (rel_bound_antitone_ioi_theory _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toMeasuredSubmoduleSystem.rel_bound _ ?_) (D.R.T.toMeasuredSubmoduleSystem.rel_bound_finite_mass_submodule_system _ _ _)
  rw [ClosedSubmoduleSystem.subInProof, SubmoduleSystem.Sub.sub_direct_sum_submodules, n_identity]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.hGrpOverIdentitySubmoduleSystemIdentity _ _ (hx j)]
    refine (grp_over_bound_low D.specializationData _ _).trans (D.specializationData.specialize.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (scalar_column_image_bound_support_le_card (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (columnImage · _) (matrix_identity_interval_integral_hanti v j)
  · rw [ClosedSubmoduleSystem.univ_identity_sup_identity_eq _ h_ss_identity_mem]
    exact scalar_column_image_bound _ _

include hx h hValuePosLimConstAddLe hℓ in
theorem e_nn_real_bound_hpure_pure (t : ℝ) : relGrpOverHpurePure D v S ϑ ≤
    ENNReal.ofReal (Z.J (linearIndependentEqInl x b v (Real.exp t) ϑ) - Z.Δ ℓ (linearIndependentEqInl x b v (Real.exp t) ϑ)) +
      relHpurePure D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := grp_over_eq_enn_real hℓ D (exp_is_admissible hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [exp_identity_hpure_pure hx] at hB
  have hpure := fun k => (D.specializationData.pure (S k)).1
  have h₁ := rel_bound_low (P := fun k => D.specializationData.specialize (S k))
    (V := fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.specializationData.specialize.monotone (h.mono hik hk)) (fun i => scalar_column_image_membership _ h_ss_identity_mem) (fun i => ?_) hValuePosLimConstAddLe.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toMeasuredSubmoduleSystem.rel_bound_trans _ _ _).trans (add_le_add ?_ (rel_bound_hpure_pure hx h D hValuePosLimConstAddLe.le t)))
    exact (D.R.T.toMeasuredSubmoduleSystem.rel_bound_to_measured_submodule_system _ _ _).trans hrel.le
  · have ho : D.specializationData.specialize (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.specializationData.realize_top Z.rep.mass).trans (n_identity _)
    rw [← ho]
    exact (grp_over_bound_low D.specializationData _ _).trans (D.specializationData.specialize.monotone (h.scalar_column_image_le_add i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((ClosedSubmoduleSystem.monotone_in_proof _ (hpure k).1 (D.specializationData.pure _).1.1).2
      (D.specializationData.specialize.monotone (h.matrix_bound_interval_integral_hanti (value_ne_zero_hpure_pure t) hValuePosLimConstAddLe hk le_rfl))).trans h₂
  · exact (D.R.T.scale_le _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h hValuePosLimConstAddLe in
theorem e_nn_real_bound_step_rank_integrals (D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ matrixStepRankIntegrals (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relGrpOverHpurePure (D ℓ) v S ϑ ≤
        ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have hMapHpurePure : ∀ᶠ t in atTop, ∀ j, FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_gt_step_interval_integral_hanti _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have hMapStepRankIntegrals : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relHpurePure (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_rel hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (hMapHpurePure.and hMapStepRankIntegrals).exists
  have hs := exp_is_admissible hx (b := b) (v := v) (ϑ := ϑ) t
  set s := linearIndependentEqInl x b v (Real.exp t) ϑ with hsdef
  obtain ⟨sh, w, hsh, hw, hle⟩ := Z.model.primeDefectAxioms.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have hEDistinct : ∀ β', jd (Matrix.fromCols 1 v) (elimIntervalIntegralHanti n (fun j => Z.F (x j)) (expExpPosHpurePure t)) (rootInProof n b (expExpPosHpurePure t) ϑ) +
      ∑ i, sh i * (β' i - rootInProof n b (expExpPosHpurePure t) ϑ i) ≤
      jd (Matrix.fromCols 1 v) (elimIntervalIntegralHanti n (fun j => Z.F (x j)) (expExpPosHpurePure t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.withShifts β') := hsh β'
    rw [rep_deg_gt hs, rep_deg_gt (s := s.withShifts β') hs] at this
    rw [← exp_identity_hpure_pure hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, w_mem_matrix hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.inl_le_step (value_ne_zero_hpure_pure t) hValuePosLimConstAddLe Z.rep.mass hEDistinct j).trans (h₁ j)
    · exact (h.inr_le_add (value_ne_zero_hpure_pure t) hValuePosLimConstAddLe Z.rep.mass hEDistinct i).trans (le_add_of_nonneg_right hε.le)
  · have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have hJImpl : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.primeDefectAxioms.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * relHpurePure (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (differentiableOnEqExp ℓ), ← mul_add]
          exact mul_le_mul_right (e_nn_real_bound_hpure_pure hx h hValuePosLimConstAddLe ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (logWeightPlusEntropy s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) (hJImpl ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
