-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import ArithmeticFoundation.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt
import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubmoduleSystem SubmoduleSystem.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem one_identity_red_bound [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem cast_identity_red_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem cast_ring_hom_transpose_eq (f : κ → ι) : intMatrixCast R (matrixKroneckerMatrices ℤ f) = matrixKroneckerMatrices R f := matrix_identity_kronecker_matrices (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem transpose_identity_red_bound (f : κ → ι) : intMatrixCast R (matrixKroneckerMatrices ℤ f).transpose = (matrixKroneckerMatrices R f).transpose := by
  rw [← cast_ring_hom_transpose_eq R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem matrix_identity_red_bound (e : ι ≃ κ) : reindexMatrix R e = matrixKroneckerMatrices R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [reindexMatrix, matrixKroneckerMatrices, h, e.eq_symm_apply]
end Cast
private theorem eval_distinct_identity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  rw [rationalImage, cast_identity_red_bound, ← Sub.h_identity]
private theorem equiv_identity_red_bound {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ι → M.Sub Unit) :
    BinaryForms.piSubspace U = Finset.univ.inf fun j => (U j).comap (matrixKroneckerMatrices K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem app_identity_closed_submodule_system_action (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPure_and_localRank_eq_rank ℓ S).1
private theorem mv_polynomial_ne_is_homogeneous (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (app_identity_closed_submodule_system_action ℓ S).1
private theorem step_le_n (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (app_identity_closed_submodule_system_action ℓ S).2.1
theorem realize_top : A.realize ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  EvalIdentityCastNeZeroCondition.x_eq_y_shift_add_bot_mem (app_identity_closed_submodule_system_action ℓ ⊤) EvalIdentityCastNeZeroCondition.is_pure_pow_and_rank (step_le_n ℓ ⊤) (by
    rw [(A.isPure_and_localRank_eq_rank ℓ ⊤).2, EvalIdentityCastNeZeroCondition.card_identity_shift_add_bot_mem, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
theorem sub_eq_bot : A.realize ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (EvalIdentityCastNeZeroCondition.x_eq_y_shift_add_bot_mem EvalIdentityCastNeZeroCondition.sub_eq_zero_direct_sum_submodules (app_identity_closed_submodule_system_action ℓ ⊥) bot_le (by rw [(A.isPure_and_localRank_eq_rank ℓ ⊥).2, EvalIdentityCastNeZeroCondition.sub_eq_zero_shift_add_bot_mem, FiniteMassSubmoduleSystem.rank_bot])).symm
theorem comap_matrix_eq (S S' : A.M.Sub ι) : A.realize ℓ (S ⊓ S') = A.realize ℓ S ⊓ A.realize ℓ S' := by
  classical
  simpa only [one_identity_red_bound, comap_one] using A.realize_inf_comap ℓ 1 S S'
theorem submodule_system_identity_red_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.realize ℓ (restrictedKernel t S) = A.realize ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
  rw [A.realize_inf_comap, sub_eq_bot]
private theorem grp_over_eq_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.realize ℓ (s.inf fun j => (S j).comap (intMatrixCast ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.realize ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realize_top ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.realize_inf_comap, ih, inf_assoc, inf_comm (s.inf _)]
theorem grp_over_eq_submodule_system {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.realize ℓ (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.realize ℓ (S j) := by
  have h := grp_over_eq_inf ℓ Finset.univ (fun j => matrixKroneckerMatrices ℤ fun i : ι => (i, j)) S
  simp only [cast_ring_hom_transpose_eq, ← product_submodules_eq_univ] at h
  rw [h, inf_eq_right]
  exact fun x hx => aeval_mem_submodule_fix_sub.2 fun p => aeval_mem_submodule_fix_sub.1 (step_le_n ℓ (S p.2) (submodule_system_iff.1 hx p.2)) p.1
open Classical in
theorem grp_over_eq_univ (U : ι → A.M.Sub Unit) : A.realize ℓ (BinaryForms.piSubspace U) =
    Finset.univ.inf fun j => (A.realize ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := grp_over_eq_inf ℓ Finset.univ (fun j : ι => matrixKroneckerMatrices ℤ fun _ : Unit => j) U
  simp only [cast_ring_hom_transpose_eq] at h
  rw [equiv_identity_red_bound, h]
  refine inf_eq_right.2 fun x hx => aeval_mem_submodule_fix_sub.2 fun j => ?_
  have := step_le_n ℓ (U j) (comap_submodule_iff_kronecker_matrices.1 (inf_iff.1 hx j (Finset.mem_univ j)))
  rwa [n_identity] at this
theorem grp_over_identity_red_bound [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.realize ℓ (rationalImage t S) = (A.realize ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_realize_le ℓ t S)
  have h' : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by rw [← cast_identity_red_bound, h, one_identity_red_bound]
  have e : (1 - intMatrixCast ℚ t * intMatrixCast ℚ s) = intMatrixCast ℚ (1 - t * s) := by
    rw [← cast_identity_red_bound, ← one_identity_red_bound ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [rationalImage, comap_submodule_identity_kronecker_matrices h', comap_submodule_identity_kronecker_matrices h, A.realize_inf_comap, e, ← top_inf_eq (Sub.comap _ ⊥), submodule_system_identity_red_bound]
  exact inf_le_inf_right _ inf_le_right
theorem rel_eq_enn_real_red_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.realize ℓ S).map t) ((A.pl ℓ).T.scale ϑ ((A.realize ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  have e := EvalIdentityCastNeZeroCondition.rel_eq_enn_real_shift_add_bot_mem t (app_identity_closed_submodule_system_action ℓ S) (submodule_system_identity_red_bound ℓ t S ▸ app_identity_closed_submodule_system_action ℓ (restrictedKernel t S)) h
  rw [← submodule_system_identity_red_bound, (A.isPure_and_localRank_eq_rank ℓ S).2, (A.isPure_and_localRank_eq_rank ℓ _).2, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteMassSubmoduleSystem.subspace_rank_nonneg _)) (mul_nonneg h (FiniteMassSubmoduleSystem.subspace_rank_nonneg _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem mul_eq_padic_val_int [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : rationalImage t S = ⊤) :
    A.localImageDefectENNReal ℓ (p * t) S = A.localImageDefectENNReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (intMatrixCast ℚ p).det := by
    rw [intMatrixCast, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : rationalImage (p * t) S = ⊤ := by
    rw [eval_distinct_identity, hS]
    exact Sub.sub_eq_top_kronecker_matrices (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (step_le_n ℓ _)
  unfold rationalImage at hS hS'
  rw [localImageDefectENNReal, localImageDefectENNReal, hS, hS', realize_top, ← Sub.h_identity,
    EvalIdentityCastNeZeroCondition.rel_identity_rel_eq_padic_val_int A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mv_polynomial_ne_is_homogeneous ℓ S)) hle, EvalIdentityCastNeZeroCondition.rel_eq_padic_val_int A ℓ hp, add_comm]

theorem local_image_defect_enn_real_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t S = 0 := 
  (A.pl ℓ).T.rel_eq_zero_of_le (grp_over_identity_red_bound ℓ h S).le
theorem rel_eq_eval_distinct (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.realize ℓ (restrictedKernel s (rationalImage t S))) ((A.realize ℓ (restrictedKernel (s * t) S)).map t) =
      A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := by
  have hXY : (A.realize ℓ S).map t ≤ A.realize ℓ (rationalImage t S) := A.map_realize_le ℓ t S
  have hK : A.realize ℓ (rationalImage t S) ⊓ Sub.comap s ⊥ ⊓ (A.realize ℓ S).map t = (A.realize ℓ S ⊓ Sub.comap (s * t) ⊥).map t := by
    rw [← Sub.comap_eq_v, map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.localImageDefectENNReal ℓ (s * t) S = A.localImageDefectENNReal ℓ s (rationalImage t S) +
      (A.pl ℓ).T.rel ((A.realize ℓ (rationalImage t S)).map s) (((A.realize ℓ S).map t).map s) := by
    rw [localImageDefectENNReal, cast_identity_red_bound, ← Sub.h_identity, ← Sub.h_identity]
    exact (A.pl ℓ).T.rel_add (Sub.mono_identity s hXY) (A.map_realize_le ℓ s (rationalImage t S))
  have h₂ := (A.pl ℓ).T.rel_identity_enn_real s hXY
  rw [← (A.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  rw [h₁, submodule_system_identity_red_bound, submodule_system_identity_red_bound, add_assoc, ← h₂]
  rfl
theorem local_image_defect_enn_real_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S ≤ A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := 
  le_self_add.trans (rel_eq_eval_distinct ℓ s t S).le
theorem local_image_defect_enn_real_zsmul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (q • t) S = A.localImageDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  classical
  have e : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.map_mem_C t _ (mv_polynomial_ne_is_homogeneous ℓ S)
  have e' : (A.realize ℓ S).map (q • t) = (A.pl ℓ).T.scale (padicValInt ℓ q) ((A.realize ℓ S).map t) := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ hC q hq, Sub.h_identity, Matrix.smul_mul, Matrix.one_mul]
  rw [localImageDefectENNReal, e, smul_mem_map_smul_eq (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (matrix_le_s q t _) (A.map_realize_le ℓ t S), e', rel_eq_enn_real_red_bound ℓ t S (Nat.cast_nonneg _), localImageDefectENNReal]
theorem local_image_defect_enn_real_block_diagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localImageDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S' := by
  have e : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [intMatrixCast, Matrix.fromBlocks_map]
  rw [localImageDefectENNReal, e, direct_sum_map_blocks, A.realize_directSum, A.realize_directSum, direct_sum_map_blocks, MeasuredSubmoduleSystem.rel_identity_filtration_heights, localImageDefectENNReal, localImageDefectENNReal]
theorem submatrix_identity_red_bound {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localImageDefectENNReal ℓ (t.submatrix f.symm e.symm) (reindexSubspace e S) = A.localImageDefectENNReal ℓ t S := by
  classical
  have he : matrixKroneckerMatrices ℤ e * matrixKroneckerMatrices ℤ e.symm = 1 := by ext; simp [matrix_eq_submatrix, matrixKroneckerMatrices, Matrix.one_apply, eq_comm]
  have hf : matrixKroneckerMatrices ℤ f * matrixKroneckerMatrices ℤ f.symm = 1 := by ext; simp [matrix_eq_submatrix, matrixKroneckerMatrices, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * matrixKroneckerMatrices ℤ e.symm = matrixKroneckerMatrices ℤ f.symm * t := by
    rw [matrix_eq_submatrix f.symm]
    ext; simp [matrixKroneckerMatrices, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : rationalImage (t.submatrix f.symm e.symm) (rationalImage (matrixKroneckerMatrices ℤ e.symm) S) = rationalImage (matrixKroneckerMatrices ℤ f.symm) (rationalImage t S) := by
    rw [← eval_distinct_identity, hc, eval_distinct_identity]
  have h₂ := grp_over_identity_red_bound ℓ he S
  have h₃ := grp_over_identity_red_bound ℓ hf (rationalImage t S)
  unfold rationalImage at h₁ h₂ h₃
  rw [localImageDefectENNReal, reindexSubspace, matrix_identity_red_bound, ← cast_ring_hom_transpose_eq, h₁, h₂, h₃, Sub.h_identity, hc, ← Sub.h_identity, MeasuredSubmoduleSystem.rel_identity_sub_bound _ hf,
    localImageDefectENNReal]
theorem act_identity_red_bound (g : renamingGroup MixedAlphabetIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t ((A.act.hom g).app ι S) = A.localImageDefectENNReal ℓ t S := by
  rw [localImageDefectENNReal, ← (A.act.hom g).app_map, ← A.localAct_realize, ← A.localAct_realize, ← (A.localAct ℓ).map g t _ (mv_polynomial_ne_is_homogeneous ℓ S),
    (A.localAct ℓ).rel g _ (mv_polynomial_ne_is_homogeneous ℓ _) _ ((A.pl ℓ).T.map_mem_C t _ (mv_polynomial_ne_is_homogeneous ℓ S)), localImageDefectENNReal]
theorem matrix_identity_red_bound_map_degree_defects [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localImageDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') := by
  have e : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, ← intMatrixCast, one_identity_red_bound]
  rw [localImageDefect, e, direct_sum_submodules_identity, A.realize_directSum, direct_sum_submodules_identity, localJoinDefect]
  simp only [Sub.matrix_eq_s]
theorem to_real_identity (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localImageDefect ℓ t S = (A.localImageDefectENNReal ℓ t S).toReal := rfl
theorem matrix_distinct {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.localImageDefectENNReal ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem e_nn_real_eq_log (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.localImageDefectENNReal ℓ t S).toReal = Real.log ℓ * A.localImageDefect ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), to_real_identity]
theorem primes_enn_real_identity {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.globalImageDefect t S = (A.globalImageDefectENNReal t S).toReal := by
  rw [globalImageDefectENNReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), globalImageDefect]
  simp only [e_nn_real_eq_log]
theorem summable_gt_log {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localImageDefect ℓ t S := by
  simpa only [e_nn_real_eq_log] using ENNReal.summable_toReal h
theorem primes_enn_real_identity_red_bound {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (q • t) S = A.globalImageDefectENNReal t S + ENNReal.ofReal (FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)|) := by
  have hsum := (has_sum_log_mul_padic_val_int q).mul_left (FiniteMassSubmoduleSystem.rank (rationalImage t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FiniteMassSubmoduleSystem.subspace_rank_nonneg _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, globalImageDefectENNReal, globalImageDefectENNReal, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [local_image_defect_enn_real_zsmul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_eq_top : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge le_top (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, (A.res P).mass])
theorem red_eq_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge bot_le (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
private theorem red_bound_map_degree_defects {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (intMatrixCast ℚ t) ≤ S') :
    (A.red P S).map (intMatrixCast _ t) ≤ A.red P S' := (A.map_red_le_and_rel_le P t S).1.trans ((A.red P).monotone h)
theorem red_eq_support_monomial (U : ι → A.M.Sub Unit) : A.red P (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun j => A.red P (U j) := by
  classical
  rw [equiv_identity_red_bound, equiv_identity_red_bound]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univ_le_b _ _ (matrix_eq_one_kronecker_matrices _ ι) fun j => ?_)
  · rw [← cast_ring_hom_transpose_eq]
    exact comap_submodule_iff_s_identity.1 (red_bound_map_degree_defects P (comap_submodule_iff_s_identity.2 (cast_ring_hom_transpose_eq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transpose_identity_red_bound]
    exact red_bound_map_degree_defects P (transpose_identity_red_bound ℚ _ ▸ matrix_le_univ U j)
theorem red_eq_submodule_system {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.red P (S j) := by
  classical
  rw [product_submodules_eq_univ fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univ_le_b _ _ (matrix_eq_one_decidable_eq _ ι J) fun j => ?_)
  · rw [← cast_ring_hom_transpose_eq, product_submodules_eq_univ]
    exact comap_submodule_iff_s_identity.1 (red_bound_map_degree_defects P (comap_submodule_iff_s_identity.2 (cast_ring_hom_transpose_eq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transpose_identity_red_bound]
    exact red_bound_map_degree_defects P (transpose_identity_red_bound ℚ _ ▸ matrix_le_product_submodules S j)
theorem red_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap (intMatrixCast ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap (intMatrixCast _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (comap_submodule_iff_s_identity.1 (red_bound_map_degree_defects P (comap_submodule_iff_s_identity.2 inf_le_right)))
theorem red_bound_matrix (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localImageDefectENNReal P t S ≠ ∞) :
    RealValuedLattice.rankDistance (A.red P (rationalImage t S)) (X.map (intMatrixCast _ t) : (A.res P).M.Sub κ) +
      RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast _ t) ⊥) ≤
    RealValuedLattice.rankDistance (A.red P S) X + 2 * A.localImageDefect P t S := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P t S
  have hkerImpl : A.red P (restrictedKernel t S) ≤ A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥ := red_eq_bot (ι := κ) P ▸ red_bound P t S ⊥
  have h₁ : RealValuedLattice.rankDistance (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) ≤ A.localImageDefect P t S := by
    rw [FiniteMassSubmoduleSystem.rank_distance_of_le hle, ← FiniteMassSubmoduleSystem.rel_eq_sub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥) =
      RealValuedLattice.rankDistance (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ) := by
    have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    have e' := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast _ t) (A.red P S)
    rw [RealValuedLattice.sup_comm_inf_comm_eq, FiniteMassSubmoduleSystem.rank_distance_of_le hkerImpl, FiniteMassSubmoduleSystem.rank_distance_of_le hle, A.rank_red, A.rank_red]
    rw [A.rank_red] at e'
    linarith
  have h₃ := FiniteMassSubmoduleSystem.sub_bound_filtration_heights (intMatrixCast _ t) (A.red P S) X
  have h₄ := RealValuedLattice.rel_triangle (A.red P (rationalImage t S)) ((A.red P S).map (intMatrixCast _ t) : (A.res P).M.Sub κ)
    (X.map (intMatrixCast _ t))
  have h₅ := RealValuedLattice.rel_triangle (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (intMatrixCast _ t) ⊥)
    (X ⊓ Sub.comap (intMatrixCast _ t) ⊥)
  linarith

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
