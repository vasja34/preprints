-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SubSumMatrixCases
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

section subFinrank
variable {M : SubmoduleSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem scalar_column_image_bound_tagged_functional_realization (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : columnImage (fun m => q m i) (U i) ≤ det_ne_zero_trunc_comap_eq q U :=
  Finset.le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem b_bound_left {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, columnImage (fun m => q m i) (U i) ≤ B) : det_ne_zero_trunc_comap_eq q U ≤ B := Finset.sup_le fun i _ => h i

theorem scalar_column_image_iff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (columnImage v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem arithmetic_action_identity_unit {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (det_ne_zero_trunc_comap_eq q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction M.W q y := by
  classical
  constructor
  · have h : det_ne_zero_trunc_comap_eq q U ≤ (univ.inf fun i => (U i).comap (matrixKroneckerMatrices ℚ fun _ : Unit => i)).map q := by
      refine b_bound_left fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := scalar_column_image_iff.1 hx
      refine ⟨Pi.single i y, inf_iff.2 fun j _ => ?_, ?_⟩
      · rw [submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [arithmetic_action_eq_sum, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := inf_iff.1 hy i (mem_univ i)
    rwa [submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices] at this
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [arithmetic_action_eq_sum]
    rw [this]
    exact (det_ne_zero_trunc_comap_eq q U).1.sum_mem fun i _ => scalar_column_image_bound_tagged_functional_realization q U i (scalar_column_image_iff.2 ⟨_, hy i, rfl⟩)

theorem sub_iff_comap_submodule_eq_direct_sum {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (mvPolynomialIffEval p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [mvPolynomialIffEval, inf_iff, mem_univ, forall_true_left]
  rfl

theorem matrix_identity_support_le_card [DecidableEq μ] (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  a_eq_b fun x => by simp only [sub_iff_comap_submodule_eq_direct_sum, arithmetic_action_eq_eval, aeval_mem_submodule_fix_sub]

theorem matrix_identity_preorder_block_theory [DecidableEq μ] (U : μ → M.Sub Unit) : det_ne_zero_trunc_comap_eq (1 : Matrix μ μ ℚ) U = mvPolynomialIffEval 1 U :=
  a_eq_b fun x => by
    simp only [sub_iff_comap_submodule_eq_direct_sum, arithmetic_action_identity_unit, arithmetic_action_eq_eval]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem sub_eq_top_left : pow μ (⊤ : M.Sub Unit) = ⊤ := a_eq_b fun x => by simp only [aeval_mem_submodule_fix_sub, x_mem_sub, implies_true]

theorem span_bound_left {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => aeval_mem_submodule_fix_sub.2 fun i => h (aeval_mem_submodule_fix_sub.1 hx i)

theorem scalar_column_image_bound (v : μ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow μ U := by
  have h := arithmetic_action_sum_mem_le (fun i (_ : Unit) => v i) U
  rwa [n_identity] at h

theorem scalar_column_image_identity (v : μ → ℚ) (U V : M.Sub Unit) : columnImage v (U ⊔ V) = columnImage v U ⊔ columnImage v V := SubmoduleSystem.Sub.sub_direct_sum_submodules _ U V

theorem b_bound_span_bound_le (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    det_ne_zero_trunc_comap_eq q U ≤ pow μ A := b_bound_left fun i => (scalar_column_image_bound _ _).trans (span_bound_left (h i))

theorem matrix_identity_function (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (Matrix.fromCols q q') (Sum.elim U U') = det_ne_zero_trunc_comap_eq q U ⊔ det_ne_zero_trunc_comap_eq q' U' := by
  refine le_antisymm (b_bound_left ?_) (sup_le (b_bound_left fun i => ?_) (b_bound_left fun i => ?_))
  · rintro (i | i)
    exacts [(scalar_column_image_bound_tagged_functional_realization q U i).trans le_sup_left, (scalar_column_image_bound_tagged_functional_realization q' U' i).trans le_sup_right]
  · exact scalar_column_image_bound_tagged_functional_realization (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact scalar_column_image_bound_tagged_functional_realization (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem matrix_identity_comap_submodule_eq_direct_sum (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (Matrix.fromRows p p') (Sum.elim K K') = mvPolynomialIffEval p K ⊓ mvPolynomialIffEval p' K' :=
  a_eq_b fun x => by simp only [sub_iff_comap_submodule_eq_direct_sum, iff_iff, arithmetic_action_eq_elim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem top_identity_comap_submodule_eq_direct_sum [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : mvPolynomialIffEval p K = ⊤ :=
  a_eq_b fun x => by simp only [sub_iff_comap_submodule_eq_direct_sum, x_mem_sub, IsEmpty.forall_iff]

theorem b_bound_sum_smul_le (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    det_ne_zero_trunc_comap_eq q U ≤ det_ne_zero_trunc_comap_eq q' U' ⊔ pow μ K := by
  classical
  refine b_bound_left fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := scalar_column_image_iff.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : columnImage (fun m => q' m j) (U i) ≤ det_ne_zero_trunc_comap_eq q' U' ⊔ pow μ K :=
    (mono_identity _ (hU j hj)).trans ((SubmoduleSystem.Sub.sub_direct_sum_submodules _ _ _).le.trans (sup_le_sup (scalar_column_image_bound_tagged_functional_realization q' U' j) (scalar_column_image_bound _ K)))
  exact h₁ (scalar_column_image_iff.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap (matrixKroneckerMatrices ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap (matrixKroneckerMatrices ℚ fun k => (i, k))

theorem iff_mem_univ_forall_true_left {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, inf_iff, mem_univ, forall_true_left, submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]
theorem iff_mem_univ_forall_true_left_left {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, inf_iff, mem_univ, forall_true_left, submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]

theorem single_identity_identity_left (S : M.Sub ι) (T : M.Sub κ) : S.rectProd T = left κ S ⊓ right ι T := by
  refine a_eq_b fun x => ?_
  rw [iff_iff, iff_mem_univ_forall_true_left, iff_mem_univ_forall_true_left_left]
  refine and_congr submodule_system_iff (submodule_system_iff_arithmetic_action.trans (submodule_system_iff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arithmetic_action_identity_s_identity Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem arithmetic_action_identity_gaussian_models [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem arithmetic_action_identity_left [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    arithmeticAction M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = arithmeticAction M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrix_identity_unit [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (mvPolynomialIffEval p K) = mvPolynomialIffEval (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  a_eq_b fun x => by simp only [iff_mem_univ_forall_true_left, sub_iff_comap_submodule_eq_direct_sum, arithmetic_action_identity_gaussian_models, Prod.forall]; exact forall_comm

theorem matrix_identity_decidable_eq [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (mvPolynomialIffEval p K) = mvPolynomialIffEval ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  a_eq_b fun x => by simp only [iff_mem_univ_forall_true_left_left, sub_iff_comap_submodule_eq_direct_sum, arithmetic_action_identity_left, Prod.forall]

theorem matrix_identity_gaussian_models [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (det_ne_zero_trunc_comap_eq q U) = det_ne_zero_trunc_comap_eq (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine a_eq_b fun x => ?_
  simp only [iff_mem_univ_forall_true_left, arithmetic_action_identity_unit]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [arithmetic_action_identity_gaussian_models, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => arithmetic_action_identity_gaussian_models q y (i, k)⟩

theorem matrix_identity_left [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (det_ne_zero_trunc_comap_eq q U) = det_ne_zero_trunc_comap_eq ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine a_eq_b fun x => ?_
  simp only [iff_mem_univ_forall_true_left_left, arithmetic_action_identity_unit]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [arithmetic_action_identity_left, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => arithmetic_action_identity_left q y (k, i)⟩
end subFinrank

theorem sub_eq_bot_left {M : FiniteMassSubmoduleSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : SubSumMatrixCases B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = det_ne_zero_trunc_comap_eq q U) ∨ ∃ p, S = mvPolynomialIffEval p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [matrix_identity_comap_submodule_eq_direct_sum, ← matrix_identity_preorder_block_theory]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, det_ne_zero_trunc_comap_eq]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact a_eq_b fun x => by simp only [sub_iff_comap_submodule_eq_direct_sum, submodule_system_iff_arithmetic_action, sub_iff_s_identity, funext_iff, Pi.zero_apply, forall_const]

end ArithmeticProofFramework.FlatRealization.TagReadTheory
