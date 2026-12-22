-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.AevalIff
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

section det_ne_zero_trunc_comap_eq
variable {M : SubmoduleSystem.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem scalar_column_image_inclusion (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : columnImage v U ≤ columnImage v U' := mono_identity _ h

theorem scalar_column_image_identity (v : σ → ℚ) (U U' : M.Sub Unit) : columnImage v (U ⊔ U') = columnImage v U ⊔ columnImage v U' := Sub.sub_direct_sum_submodules _ _ _

theorem scalar_column_image_bound (v : σ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow σ U := by
  simpa only [n_identity, columnImage] using arithmetic_action_sum_mem_le (Matrix.of fun i (_ : Unit) => v i) U

theorem scalar_column_image_eq_bot (U : M.Sub Unit) : columnImage (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (comap_submodule_iff_s_identity.2 (le_top.trans (comap_submodule_eq_top _).ge))

theorem span_bound_left {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.aeval_mem_submodule_fix_sub.2 fun i => h (Sub.aeval_mem_submodule_fix_sub.1 hx i)

theorem scalar_column_image_bound_tagged_functional_realization (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : columnImage (fun m => q m i) (U i) ≤ det_ne_zero_trunc_comap_eq q U :=
  le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem sup_mono_fun_le (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : det_ne_zero_trunc_comap_eq q U ≤ det_ne_zero_trunc_comap_eq q U' :=
  sup_mono_fun fun i _ => scalar_column_image_inclusion _ (h i)

theorem b_bound_span_bound_le (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    det_ne_zero_trunc_comap_eq q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (scalar_column_image_inclusion _ (h i)).trans (scalar_column_image_bound _ _)

theorem scalar_column_image_bound_univ_induction_on_gt (v : σ → ℚ) (U K : M.Sub Unit) : columnImage v (U ⊔ K) ≤ columnImage v U ⊔ pow σ K := by
  rw [scalar_column_image_identity]
  exact sup_le_sup_left (scalar_column_image_bound _ _) _

theorem le_antisymm_sup_le_eq_univ_induction_on_gt {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, columnImage (fun m => q m i) (U i) ⊔ T = columnImage (fun m => q' m i) (U' i) ⊔ T) : det_ne_zero_trunc_comap_eq q U ⊔ T = det_ne_zero_trunc_comap_eq q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (scalar_column_image_bound_tagged_functional_realization q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (scalar_column_image_bound_tagged_functional_realization q U i) T))

theorem matrix_identity_function (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (Matrix.fromCols q q') (Sum.elim U U') = det_ne_zero_trunc_comap_eq q U ⊔ det_ne_zero_trunc_comap_eq q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (scalar_column_image_bound_tagged_functional_realization q U _), le_sup_of_le_right (scalar_column_image_bound_tagged_functional_realization q' U' _)]
  · exact scalar_column_image_bound_tagged_functional_realization (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact scalar_column_image_bound_tagged_functional_realization (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem matrix_identity_support_le_card (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine a_eq_b fun x => ?_
  rw [mvPolynomialIffEval, inf_iff, Sub.aeval_mem_submodule_fix_sub]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← arithmetic_action_identity_s_identity (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact submodule_system_iff_arithmetic_action

theorem matrix_identity_preorder_block_theory (U : M.Sub Unit) : det_ne_zero_trunc_comap_eq (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (b_bound_span_bound_le _ fun _ => le_rfl) ?_
  rw [← matrix_identity_support_le_card]
  refine univ_le_b _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => scalar_column_image_bound_tagged_functional_realization 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem le_antisymm_sup_le_eq (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (span_bound_left le_sup_left) (span_bound_left le_sup_right))
  rw [← matrix_identity_preorder_block_theory, ← matrix_identity_preorder_block_theory U]
  exact Finset.sup_le fun j _ => (scalar_column_image_bound_univ_induction_on_gt _ _ _).trans (sup_le_sup_right (scalar_column_image_bound_tagged_functional_realization 1 (fun _ => U) j) _)
end det_ne_zero_trunc_comap_eq

section rel
variable (M : MeasuredSubmoduleSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_bound_matrix_unfold (A B C : M.toSubmoduleSystem.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_bound_trans _ (C ⊔ B) _).trans (add_le_add (M.rel_le_enn_real _ _ _) (M.rel_sup_left _ _).le)

theorem rel_bound_gaussian_models {J : Type} (s : Finset J) (A : J → M.toSubmoduleSystem.Sub σ) (C : M.toSubmoduleSystem.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_bound_matrix_unfold M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_bound_univ_induction_on_gt (q : Matrix σ ι ℚ) (U X : ι → M.toSubmoduleSystem.Sub Unit) {T : M.toSubmoduleSystem.Sub σ}
    (h : ∀ i, columnImage (fun m => q m i) (X i) ≤ T) : M.rel (det_ne_zero_trunc_comap_eq q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_bound_gaussian_models M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_bound _ (h i)).trans (M.rel_bound_finite_mass_submodule_system _ _ _))
end rel

section logPos
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_eq_sup (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => columnImage (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => columnImage (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, columnImage (fun m => q m i) (U i) ≤ pow σ A := fun i => (scalar_column_image_inclusion _ (hA i)).trans (scalar_column_image_bound _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.hReadEqBot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.hTBound _ _ _ le_sup_right (sup_le (up j) (span_bound_left hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (span_bound_left hBA)), ih]
    exact congrArg (· ⊔ _) (W.matrixSubReindex _ _ (by rw [n_identity]; exact hB j) (by rw [n_identity]; exact hA j))

theorem read_eq_rel_univ_induction_on_gt (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FiniteMassSubmoduleSystem.rank (columnSpan v fun i => W.read Unit (U i)) =
      (M.rel (det_ne_zero_trunc_comap_eq (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel_identity_le_length_append_of_length_eq_zero _ _ _ le_sup_right (sup_le (b_bound_span_bound_le _ hA) (span_bound_left hBA)) le_rfl (span_bound_left hBA), det_ne_zero_trunc_comap_eq,
    read_eq_sup W hBA _ hB hA, W.hReadEqBot, columnSpan, ← Finset.sup_univ_eq_iSup]
  rfl
end logPos

section rangeWittVector
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_identity_comap_submodule (ρ : PreorderSubMonotoneTagData r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [PreorderSubMonotoneTagData.low]

theorem basic_empty_gt (k : R) : PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [s_identity_lattice_systems_and_degrees (_ ⊓ _) ⊥, s_identity_lattice_systems_and_degrees (_ ⊓ _) ⊥, Sub.sub_eq_bot_submodule_system, Sub.sub_eq_bot_submodule_system, bot_sup_eq, bot_sup_eq, low_identity_comap_submodule,
    low_identity_comap_submodule] at this

theorem univ_induction_on_gt {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) σ (det_ne_zero_trunc_comap_eq q U ⊔ pow σ (ρ.K k)) (det_ne_zero_trunc_comap_eq q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [det_ne_zero_trunc_comap_eq, det_ne_zero_trunc_comap_eq]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using basic_empty_gt k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (columnImage _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_identity_comap_submodule, columnImage] using (h j).map (Matrix.of fun m _ => q m j)
end rangeWittVector

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
