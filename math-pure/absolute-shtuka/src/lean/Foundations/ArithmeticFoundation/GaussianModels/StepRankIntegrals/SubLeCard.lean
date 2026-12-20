-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.BotLtStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem scalar_column_image_bound_sub_le_card (w : ρ → K) (Z U : M.Sub Unit) : columnImage w (Z ⊓ U) ≤ Z.pow ρ ⊓ columnImage w U := by
  refine le_inf ?_ (scalar_column_image_inclusion w inf_le_right)
  have h := arithmetic_action_sum_mem_le (Matrix.of fun j (_ : Unit) => w j) Z
  rw [n_identity] at h
  exact (scalar_column_image_inclusion w inf_le_left).trans h

theorem card_identity_sub_le_card (z : M.F) : (subFiniteMassSubmoduleSystemSub ρ z).firstMoment = Fintype.card ρ * z.firstMoment := by
  rw [L2Filtration.step_identity_step_gt, L2Filtration.step_identity_step_gt, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [step_identity_finite_mass_submodule_system_sub, sub_card_eq, sub_eq_card_finite_mass_submodule_system_sub, FiniteMassSubmoduleSystem.sub_eq_card_bot_lt_step, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem step_bound_in_proof_sub_le_card [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subBotLtStep hvImpl (fun i => z ⊞₂ y i) β).step b ≤ (subFiniteMassSubmoduleSystemSub ρ z ⊞₂ subBotLtStep hvImpl y β).step b := by
  rw [L2Filtration.step_eq_icc]
  refine le_iInf₂ fun c hc => (step_iff_submodule_system hvImpl).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [L2Filtration.step_eq_icc]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (scalar_column_image_inclusion _ split).trans ((FiniteMassSubmoduleSystem.submodule_system_eq_sub _ _).trans_le (iSup_mono fun a => ?_))
  refine (scalar_column_image_bound_sub_le_card _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (step_iff_submodule_system hvImpl).1 le_rfl i

omit [Fintype κ] in
theorem map_le_mono_le (d : LaxHom M M') (U : κ → M.Sub Unit) :
    columnSpan v (fun i => d.app Unit (U i)) ≤ d.app ρ (columnSpan v U) :=
  s_bound_matrix_eq_inl fun i => (d.map_le _ (U i)).trans ((d.app ρ).mono (scalar_column_image_bound_matrix_eq_inl v U i))

omit [Fintype κ] in
theorem trans_eq_le_sub_le_card (d : LaxHom M M') (U : κ → M.Sub Unit) :
    rank (columnSpan v fun i => d.app Unit (U i)) ≤ rank (columnSpan v U) :=
  (pow_le_pow_left_succ_le_succ_le (map_le_mono_le d U)).trans_eq (d.rank_app ρ _)

theorem sub_identity_mono_le_sub_le_card {ι : Type} [Fintype ι] (C : M.SubAntiAntitoneCastSuccLeSuccData) {t : Matrix ρ ι K}
    (g_eq_inl : ∀ N : FiniteMassSubmoduleSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.subFiniteMassSystems ρ (S.map t) ≤ (C.subFiniteMassSystems ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.sub_identity_lipschitz_with
  rw [← hφ, ← hφ]
  refine (φ.mono ((SubmoduleSystem.iff_sub_iff_sub.2 fun j => ?_).trans_eq (SubmoduleSystem.sub_theore_gt t _))).trans_eq (φ.app_map t _)
  rcases h j.castSucc with hj | hj
  · have top : subFiniteMassSubmoduleSystemLaxHom (C.coeff_le_card j) ι S = ⊤ := by
      rw [← top_le_iff, ← top_identity_finite_mass_submodule_system_lax_hom (C.coeff_le_card j) ι, iff_sup_le_iff_and_iff_left, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((g_eq_inl _).symm.trans (by rw [top]))
  · exact (le_antisymm_sub_identity_eq _ t hj).le

theorem le_antisymm_image_gt [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    rank (columnSpan v fun i => C.subFiniteMassSystems Unit (U i)) = rank (columnSpan v U) := by
  refine le_antisymm (trans_eq_le_sub_le_card C.valueNonnegPolynomialLe U) ((C.valueNonnegPolynomialLe.rank_app ρ _).ge.trans (pow_le_pow_left_succ_le_succ_le ?_))
  have image : ∀ {N : FiniteMassSubmoduleSystem.{u} K} (V : κ → N.Sub Unit),
      columnSpan v V = (SubmoduleSystem.Sub.pi V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => submodule_system_identity_length (intMatrixCast K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = SubmoduleSystem.Sub.pi fun _ => c := fun c =>
    SubmoduleSystem.Sub.ext fun x => by
      rw [aeval_mem_submodule_fix_sub, submodule_system_iff]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (sub_identity_mono_le_sub_le_card C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.valueNonnegPolynomialLe.submodule_system_identity_lipschitz_with U))
  · rw [← sub_eq_top_image, ← image]
    exact top_identity_imp hvImpl
  · rw [pow]
    exact (h j).imp sub_bound_order_on_submodules sub_bound_order_on_submodules

theorem sub_le_card_step_rank_integrals [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    rank (columnSpan v U) - rank (columnSpan v fun i => C.subFiniteMassSystems Unit (U i)) ≤ Fintype.card κ * (rank A - rank B) := by
  have up : rank (columnSpan v U) - rank (columnSpan v fun _ => B) ≤ Fintype.card κ * (rank A - rank B) := by
    refine (sub_le_sum_matrix_eq_inl v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (pow_le_pow_left_succ_le_succ_le (hA i)) _
  have keep := le_antisymm_image_gt hvImpl C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : rank (columnSpan v fun _ => C.subFiniteMassSystems Unit B) ≤ rank (columnSpan v fun i => C.subFiniteMassSystems Unit (U i)) :=
    pow_le_pow_left_succ_le_succ_le (monotone_in_proof_matrix_eq_inl v fun i => (C.subFiniteMassSystems Unit).mono (hB i))
  linarith

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
