-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open Finset Matrix
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem sub_iff_comap_submodule_eq_direct_sum {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (mvPolynomialIffEval p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [mvPolynomialIffEval, inf_iff, mem_univ, forall_true_left]
  rfl

theorem matrix_identity_comap_submodule_eq_direct_sum (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (fromRows p p') (Sum.elim K K') = mvPolynomialIffEval p K ⊓ mvPolynomialIffEval p' K' :=
  a_eq_b fun x => by simp only [sub_iff_comap_submodule_eq_direct_sum, Sub.iff_iff, arithmetic_action_eq_elim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem from_blocks_eq_direct_sum_submodules_comap_submodule_eq_direct_sum (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (fromBlocks p 0 0 p') (Sum.elim K K') = (mvPolynomialIffEval p K).directSum (mvPolynomialIffEval p' K') :=
  a_eq_b fun x => by
    simp only [sub_iff_comap_submodule_eq_direct_sum, direct_sum_submodules_iff_inl, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem top_identity_comap_submodule_eq_direct_sum [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : mvPolynomialIffEval p K = ⊤ := by simp [mvPolynomialIffEval]

theorem univ_inf (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').comap m = mvPolynomialIffEval (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  a_eq_b fun x => by
    simp only [sub_iff_comap_submodule_eq_direct_sum, submodule_system_iff_arithmetic_action, Sub.aeval_mem_submodule_fix_sub, inf_iff, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem matrix_eq_univ_comap_submodule_eq_direct_sum (K : κ → M.Sub Unit) : mvPolynomialIffEval (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (comap · (K k)) this).trans (comap_one _)

theorem matrix_eq_univ (U : ι → M.Sub Unit) : det_ne_zero_trunc_comap_eq (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.matrix_eq_s _)

theorem mul_identity_comap_submodule_eq_direct_sum (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (det_ne_zero_trunc_comap_eq q U).map p = det_ne_zero_trunc_comap_eq (p * q) U := by
  unfold det_ne_zero_trunc_comap_eq
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.sub_direct_sum_submodules p) (Sub.sub_eq_bot_submodule_system p)]
  exact sup_congr rfl fun i _ => Sub.h_identity p _ (U i)

theorem matrix_identity_function (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (fromCols q q') (Sum.elim U U') = det_ne_zero_trunc_comap_eq q U ⊔ det_ne_zero_trunc_comap_eq q' U' := by
  unfold det_ne_zero_trunc_comap_eq
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem from_blocks_eq_direct_sum_submodules (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (fromBlocks q 0 0 q') (Sum.elim U U') = (det_ne_zero_trunc_comap_eq q U).directSum (det_ne_zero_trunc_comap_eq q' U') := by
  classical
  have h := direct_sum_submodules_identity (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (det_ne_zero_trunc_comap_eq q U) (det_ne_zero_trunc_comap_eq q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matrix_eq_s, mul_identity_comap_submodule_eq_direct_sum, mul_identity_comap_submodule_eq_direct_sum] at h
  rw [h, ← matrix_identity_function, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem comap_submodule_eq_direct_sum {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).comap t =
      (X.directSum X' ⊓ (L.pow κ).comap (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have hEvalEqBy : ∀ {l}, l ∈ (L.pow ι).1 → arithmeticAction M.W t l ∈ (L.pow κ).1 := fun hl => arithmetic_action_sum_mem_le t L ⟨_, hl, rfl⟩
  refine a_eq_b fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := add_iff_s_identity.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := add_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 h')
    refine add_iff_s_identity.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, submodule_system_iff_arithmetic_action.2 ?_⟩, rfl⟩, l, hl, by simp [arithmetic_action_from_cols]⟩
    have : arithmeticAction M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - arithmeticAction M.W t l := by
      rw [map_add] at e
      simp only [arithmetic_action_from_cols, arithmetic_action_identity, arithmetic_action_neg, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (hEvalEqBy hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := add_iff_s_identity.1 h
    obtain ⟨hy, hy'⟩ := direct_sum_submodules_iff_inl.1 hz₀
    refine ⟨add_iff_s_identity.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [arithmetic_action_from_cols]⟩, submodule_system_iff_arithmetic_action.2 <|
      add_iff_s_identity.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (submodule_system_iff_arithmetic_action.1 hz) (hEvalEqBy hl), ?_⟩⟩
    simp only [arithmetic_action_from_cols, arithmetic_action_identity, arithmetic_action_neg, arithmetic_action_eq_zero, map_add, add_zero]
    abel

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
