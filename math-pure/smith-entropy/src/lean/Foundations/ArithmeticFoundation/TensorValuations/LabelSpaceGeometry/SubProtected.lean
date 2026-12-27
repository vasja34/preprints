-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import TensorFoundation.TensorValuationMetrics.Module

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def MvPolynomialSubmoduleSubgroupData (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem univ_sub_sub_protected {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    IsRationalTensorRestriction (equalityTensor (A := A) (univ : Finset V)) (equalityTensor (A := Fin J) univ) :=
  IsRationalTensorRestriction.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [equalityTensor]

theorem MvPolynomialSubmoduleSubgroupData.univ_univ_sub {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) : MvPolynomialSubmoduleSubgroupData J S T :=
  h.trans ((univ_sub_sub_protected hA).kronecker_map_eq_trace (IsRationalTensorRestriction.refl_impl T))

theorem MvPolynomialSubmoduleSubgroupData.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : IsRationalTensorRestriction S' S)
    (h : MvPolynomialSubmoduleSubgroupData J S T) : MvPolynomialSubmoduleSubgroupData J S' T := h'.trans h

theorem MvPolynomialSubmoduleSubgroupData.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T)
    (h' : IsRationalTensorRestriction T T') : MvPolynomialSubmoduleSubgroupData J S T' := h.trans ((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace h')

protected theorem MvPolynomialSubmoduleSubgroupData.kronecker_map_eq_trace {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T) (h' : MvPolynomialSubmoduleSubgroupData J' S' T') : MvPolynomialSubmoduleSubgroupData (J * J') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  refine MvPolynomialSubmoduleSubgroupData.univ_univ_sub (A := Fin J × Fin J') (by simp) ((IsRationalTensorRestriction.kronecker_map_eq_trace h h').trans ?_)
  refine IsRationalTensorRestriction.trans (T := tensorKroneckerProduct (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (equalityTensor (A := Fin J') univ)) (tensorKroneckerProduct T T')) ?_
    ((of_isomorphic_equiv_univ univ).1.finrank_bound.kronecker_map_eq_trace (IsRationalTensorRestriction.refl_impl _))
  exact IsRationalTensorRestriction.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensorKroneckerProduct]; ring

protected theorem MvPolynomialSubmoduleSubgroupData.finrank_eq_submodule {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T) (n : ℕ) :
    MvPolynomialSubmoduleSubgroupData (J ^ n) (tensorPower n S) (tensorPower n T) :=
  MvPolynomialSubmoduleSubgroupData.univ_univ_sub (A := Fin n → Fin J) (by simp) <| (IsRationalTensorRestriction.finrank_eq_submodule h n).trans <| (of_isomorphic_equiv_of_isomorphic _ _ n).1.finrank_bound.trans <|
    (of_isomorphic_equiv_labelled_tensors univ n).1.finrank_bound.kronecker_map_eq_trace (IsRationalTensorRestriction.refl_impl _)

theorem MvPolynomialSubmoduleSubgroupData.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    MvPolynomialSubmoduleSubgroupData (Fintype.card (∀ v, X v)) S T := by
  classical
  refine MvPolynomialSubmoduleSubgroupData.univ_univ_sub (A := ∀ v, X v) rfl ((IsRationalTensorRestriction.mv_polynomial_identity S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : IsRationalTensorRestriction (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := IsRationalTensorRestriction.prod_gt_of_isomorphic (fun _ _ => 1) hT
  refine IsRationalTensorRestriction.trans (T := tensorKroneckerProduct (equalityTensor (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace one)
  exact IsRationalTensorRestriction.sub' (fun _ a => (a, ())) fun x => by simp [tensorKroneckerProduct]

theorem push_in_proof_sub_protected (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact IsRationalTensorRestriction.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_in_proof_label_space_geometry (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction (push id S) S := IsRationalTensorRestriction.sub' (fun v z => z v) fun _ => rfl

theorem matrix_bound_sub_protected [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V → ℝ} (hφ : MulUnusedSectionVarsTheory.SubmoduleAddSubmonoid φ) :
    φ (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (push id S)) ≤ φ (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (push id T)) := by
  obtain ⟨F, hF⟩ := TensorValuation.log_identity_comap_submodule hφ
  have differentiableOnEqExp := h F
  rw [hF, hF] at differentiableOnEqExp
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 (id : V → V))
  have hT := hφ.log_bound_is_closed_i_inter_prod_p_unit _ t ht
  rcases (hφ.value_nonneg_labelled_tensor (MulUnusedSectionVarsTheory.matrixSubIsClosedIInter (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 differentiableOnEqExp

theorem sub_le_rexp [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower (m * k) S) (tensorPower (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (value_ne_zero_node_gt_add (push_ne_zero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, hJImpl, R, hR, hsum⟩ := MulUnusedSectionVarsTheory.eval_identity_split (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id S)) (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.value_nonneg_labelled_tensor _) (matrix_bound_sub_protected h0 h hφ) k
  refine ⟨m, J, hm, hJImpl, ?_⟩
  have evalEqFderiv : MvPolynomialSubmoduleSubgroupData J (tensorPower m (tensorPower k (push id S))) (tensorPower m (tensorPower k (push id T))) := by
    have := IsRationalTensorRestriction.mpr_in_proof (S := R) (T := tensorPower m (tensorPower k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (evalEqFderiv.left ((of_isomorphic_equiv S m k).1.finrank_bound.trans (((push_in_proof_sub_protected S).finrank_eq_submodule k).finrank_eq_submodule m))).right
    ((((push_in_proof_label_space_geometry T).finrank_eq_submodule k).finrank_eq_submodule m).trans (of_isomorphic_equiv T m k).2.finrank_bound)

theorem MvPolynomialSubmoduleSubgroupData.det_gt_from_blocks [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : MvPolynomialSubmoduleSubgroupData J (tensorPower N S) (tensorPower N T)) (l r : ℕ) :
    MvPolynomialSubmoduleSubgroupData (J ^ l * Fintype.card (∀ v, X v) ^ r) (tensorPower (l * N + r) S) (tensorPower (l * N + r) T) :=
  ((((h.finrank_eq_submodule l).left (of_isomorphic_equiv S l N).1.finrank_bound).right (of_isomorphic_equiv T l N).2.finrank_bound).kronecker_map_eq_trace ((MvPolynomialSubmoduleSubgroupData.card S h0).finrank_eq_submodule r)).left
    (single_eq_mul S _ r).1.finrank_bound |>.right (single_eq_mul T _ r).2.finrank_bound

theorem pow_le_exp_sub_protected {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hJImpl : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left hJImpl l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem exp_bound_sub_protected [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower n S) (tensorPower n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have mvPolynomialInProof : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, hJImpl, hcov⟩ := sub_le_rexp h0 h k
  set c := Fintype.card (∀ v, X v)
  have hrestImpl : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [hrestImpl] with n hn
  have hdivImpl : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, hdivImpl ▸ hcov.det_gt_from_blocks h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := pow_le_exp_sub_protected (l := n / (m * k)) hk hJImpl (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 mvPolynomialInProof)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end ArithmeticProofFramework.SpaceAnalyticAtCondition
