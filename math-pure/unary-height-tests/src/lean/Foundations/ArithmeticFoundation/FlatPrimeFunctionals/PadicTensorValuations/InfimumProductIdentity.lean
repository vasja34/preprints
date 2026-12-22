-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.Congr
import ArithmeticFoundation.TensorValuations.LabelledTensors.PolynomialBound
import ArithmeticFoundation.TensorValuations.LabelledTensors.ExistsPolynomial
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem SInfData.prod_identity_directed_e {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → SInfData V) :
    ∃ w : SInfData V, ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum) := SInfDataProtectedConditionCondition.integral_in_proof fun i => .eval_eq_sum (z i)

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hG0Impl



theorem m_bound_sum_le_log (hT : Integral T) (h0 : T ≠ 0) : rankClosure F ℓ G T y ≤ F.val (labelledTensor T y) := by
  have := Fact.mk hℓ
  refine ExpPolynomialCondition.m_bound_sum_le_log hG0Impl ?_ h0 one_pos
  simpa [F.pow] using ExpPolynomialCondition.derivative_eq_hahn_series (F := F) (G := G) (y := y) (PadicNormCondition.map_ne_zero_pow_ne_zero (ℓ := ℓ) (hT.finrank_eq_submodule 1))

theorem imp_mono_subset (h : MaxCondition S T) (h0 : S ≠ 0) : rankClosure F ℓ G S y ≤ rankClosure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mul_pos_sum_le_log hG0Impl (h.finrank_bound.lam_ne_zero h0) ha
  exact (hd.finrank_bound_protected_padic_val_rat hG0Impl (h.finrank_eq_submodule n)).m_bound_sum_le_log hG0Impl h0 hn

theorem add_bound_infimum_product_identity (hS : S ≠ 0) (hT : T ≠ 0) : rankClosure F ℓ G (tensorKroneckerProduct S T) y ≤ rankClosure F ℓ G S y + rankClosure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((at_top_in_proof_sum_le_log hG0Impl hS ha).and (at_top_in_proof_sum_le_log hG0Impl hT hb))).exists
  exact ExpPolynomialCondition.m_bound_sum_le_log hG0Impl (mul_add (n : ℝ) a b ▸ (h1.kronecker_map_eq_trace hG0Impl h2).finrank_bound_protected_padic_val_rat hG0Impl (of_isomorphic_equiv_of_isomorphic S T n).1) (value_ne_zero_of_isomorphic hS hT) hn

theorem subring_identity_infimum_product_identity (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : rankClosure F ℓ G (tensorPower n T) y = n * rankClosure F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := mul_pos_sum_le_log hG0Impl h0 ha
    refine ExpPolynomialCondition.m_bound_sum_le_log hG0Impl ?_ (value_ne_zero_node_gt_add h0 n) hm
    rw [mul_left_comm]
    exact (hd.finrank_eq_submodule hG0Impl n).finrank_bound_protected_padic_val_rat hG0Impl
      (MaxCondition.sub' (T := tensorPower n (tensorPower m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := mul_pos_sum_le_log hG0Impl (value_ne_zero_node_gt_add h0 n) ha
    have := (hd.finrank_bound_protected_padic_val_rat hG0Impl (of_isomorphic_equiv T m n).1).mul_le_r hG0Impl h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem padic_val_rat_bound_infimum_product_identity (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    rankClosure F ℓ G (c • T) y ≤ rankClosure F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := mul_pos_sum_le_log hG0Impl h0 ha
  refine ExpPolynomialCondition.m_bound_sum_le_log hG0Impl ?_ (smul_ne_zero hc h0) hn
  rw [show tensorPower n (c • T) = c ^ n • tensorPower n T from funext fun _ => by simp [tensorPower, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hG0Impl (c ^ n)

theorem padic_val_rat_identity_infimum_product_identity (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : rankClosure F ℓ G (c • T) y = rankClosure F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (padic_val_rat_bound_infimum_product_identity hℓ hG hG0Impl h0 hc) ?_
  have := padic_val_rat_bound_infimum_product_identity hℓ hG hG0Impl (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem le_of_forall_gt_imp_ge_of_dense_mul_pos_le {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) :
    rankClosure F ℓ G S y ≤ rankClosure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mul_pos_sum_le_log hG0Impl (h.lam_ne_zero h0) ha
  have := hd.r_bound_exists_polynomial hG hG0Impl (h.finrank_eq_submodule n) (value_ne_zero_node_gt_add h0 n)
  rw [subring_identity_infimum_product_identity hℓ hG hG0Impl h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem polynomial_bound_labelled_tensors (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, tensorPower n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (labelledTensor T y) - rankClosure F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (labelledTensor U y) ≤ n * F.val (labelledTensor T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [at_top_in_proof_sum_le_log (F := F) (ℓ := ℓ) (y := y) hG0Impl h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, hvImpl⟩ :=
    hn.polynomial_bound_labelled_tensors hG hG0Impl (hT.finrank_eq_submodule n) (n * (F.val (labelledTensor T y) - rankClosure F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (hvImpl h).trans_eq (by ring)⟩

private theorem polynomial_bound_padic_tensor_valuations (hS : S ≠ 0) (hT : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    rankClosure F ℓ G (tensorKroneckerProduct S (tensorKroneckerProduct T U)) y ≤ rankClosure F ℓ G (tensorKroneckerProduct S T) y + F.val (labelledTensor U y) :=
  (imp_mono_subset hℓ hG hG0Impl (of_isomorphic_equiv_finrank_bound S T U).2 (value_ne_zero_of_isomorphic hS (value_ne_zero_of_isomorphic hT hU.lam_ne_zero))).trans
    ((add_bound_infimum_product_identity hℓ hG hG0Impl (value_ne_zero_of_isomorphic hS hT) hU.lam_ne_zero).trans
      (add_le_add le_rfl (m_bound_sum_le_log hℓ hG hG0Impl hU.valuation_le_mul hU.lam_ne_zero)))

omit hℓ hG hG0Impl in
private theorem a_bound_infimum_product_identity {a : ℝ} (h : ∀ z : SInfData V, a ≤ rankClosure F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)) :
    a ≤ sInfPolynomial F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem polynomial_lt_s {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y < s) :
    ∃ w : SInfData V, ∀ i, T i ≠ 0 → rankClosure F ℓ G (tensorKroneckerProduct (T i) w.evalEqSum) y - F.val (labelledTensor w.evalEqSum y) < s := by
  let d (i : ι) (z : SInfData V) : ℝ := rankClosure F ℓ G (tensorKroneckerProduct (T i) z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)
  have hz (i : ι) : ∃ z : SInfData V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (a_bound_infimum_product_identity fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : SInfData V} (hw : ProtectedCondition w.evalEqSum (tensorKroneckerProduct z.evalEqSum z'.evalEqSum)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := imp_mono_subset hℓ hG hG0Impl ((MaxCondition.refl_impl (T i)).kronecker_map_eq_trace hw.1) (value_ne_zero_of_isomorphic hi w.value_ne_zero_s_inf_integral)
    have h2 := polynomial_bound_padic_tensor_valuations hℓ hG hG0Impl hi z.value_ne_zero_s_inf_integral (.eval_eq_sum z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.value_ne_zero_s_inf_integral z'.value_ne_zero_s_inf_integral)
    simp only [d]
    linarith
  have : IsTrans (SInfData V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (SInfData V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : SInfData V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (SInfDataProtectedConditionCondition.eval_eq_sum z).kronecker_map_eq_trace (.eval_eq_sum z')
    ⟨w, key hw, key ⟨hw.1.trans (of_isomorphic_equiv_protected_condition _ _).1, (of_isomorphic_equiv_protected_condition _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : LamInProof F ℓ G y)
include ht

theorem polynomial_bound_s_inf_data (h0 : T ≠ 0) (z : SInfData V) :
    sInfPolynomial F ℓ G T y ≤ rankClosure F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := imp_mono_subset hℓ hG hG0Impl (S := T x • w.evalEqSum) (T := tensorKroneckerProduct T w.evalEqSum) (MaxCondition.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.value_ne_zero_s_inf_integral)
  rw [padic_val_rat_identity_infimum_product_identity hℓ hG hG0Impl w.value_ne_zero_s_inf_integral hx] at h
  linarith [ht w]

private theorem polynomial_bound_s_inf_data_protected_condition_condition (h0 : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    sInfPolynomial F ℓ G T y ≤ rankClosure F ℓ G (tensorKroneckerProduct T U) y - F.val (labelledTensor U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 w).trans
    (sub_le_sub_right (imp_mono_subset hℓ hG hG0Impl ((MaxCondition.refl_impl T).kronecker_map_eq_trace hw.1) (value_ne_zero_of_isomorphic h0 w.value_ne_zero_s_inf_integral)) _)

theorem polynomial_bound_infimum_product_identity (hT : Integral T) (h0 : T ≠ 0) : sInfPolynomial F ℓ G T y ≤ F.val (labelledTensor T y) := by
  let z : SInfData V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := m_bound_sum_le_log hℓ hG hG0Impl (hT.kronecker_map_eq_trace z.valuation_le_mul) (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral)
  rw [F.mul _ _ y h0 z.value_ne_zero_s_inf_integral] at h
  linarith [polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 z]

theorem sub_identity_infimum_product_identity (h0 : T ≠ 0) : sInfPolynomial F ℓ G ((ℓ : ℚ) • T) y = sInfPolynomial F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : SInfData V) : rankClosure F ℓ G (tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum) y = rankClosure F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - 1 := by
    rw [show tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum = (ℓ : ℚ) • tensorKroneckerProduct T z.evalEqSum from funext fun _ => mul_assoc _ _ _,
      padic_val_rat_identity_infimum_product_identity hℓ hG hG0Impl (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (a_bound_infimum_product_identity fun z => ?_)) (a_bound_infimum_product_identity fun z => ?_)
  · linarith [polynomial_bound_s_inf_data hℓ hG hG0Impl ht (smul_ne_zero hc h0) z, key z]
  · linarith [polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 z, key z]

theorem a_bound_polynomial_bound_le (h : MaxCondition S T) (h0 : S ≠ 0) : sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  a_bound_infimum_product_identity fun z => (polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 z).trans
    (sub_le_sub_right (imp_mono_subset hℓ hG hG0Impl (h.kronecker_map_eq_trace (MaxCondition.refl_impl _)) (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral)) _)

theorem add_bound_padic_tensor_valuations (hS : S ≠ 0) (hT : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct S T) y ≤ sInfPolynomial F ℓ G S y + sInfPolynomial F ℓ G T y := by
  refine sub_le_iff_le_add.1 (a_bound_infimum_product_identity fun z => sub_le_comm.1 (a_bound_infimum_product_identity fun w => ?_))
  have h1 := polynomial_bound_s_inf_data_protected_condition_condition hℓ hG hG0Impl ht (value_ne_zero_of_isomorphic hS hT) ((SInfDataProtectedConditionCondition.eval_eq_sum z).kronecker_map_eq_trace (.eval_eq_sum w))
  have h2 := imp_mono_subset hℓ hG hG0Impl (S := tensorKroneckerProduct (tensorKroneckerProduct S T) (tensorKroneckerProduct z.evalEqSum w.evalEqSum)) (T := tensorKroneckerProduct (tensorKroneckerProduct S z.evalEqSum) (tensorKroneckerProduct T w.evalEqSum))
    (MaxCondition.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (value_ne_zero_of_isomorphic (value_ne_zero_of_isomorphic hS hT) (value_ne_zero_of_isomorphic z.value_ne_zero_s_inf_integral w.value_ne_zero_s_inf_integral))
  have h3 := add_bound_infimum_product_identity hℓ hG hG0Impl (value_ne_zero_of_isomorphic hS z.value_ne_zero_s_inf_integral) (value_ne_zero_of_isomorphic hT w.value_ne_zero_s_inf_integral)
  rw [F.mul _ _ y z.value_ne_zero_s_inf_integral w.value_ne_zero_s_inf_integral] at h1
  linarith

theorem mul_identity_infimum_product_identity (n : ℕ) (h0 : T ≠ 0) : sInfPolynomial F ℓ G (tensorPower n T) y = n * sInfPolynomial F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (a_bound_infimum_product_identity fun z => sub_nonneg.2 ((ht z).trans (imp_mono_subset hℓ hG hG0Impl ?_ z.value_ne_zero_s_inf_integral)))
    · simpa [F.pow] using polynomial_bound_infimum_product_identity hℓ hG hG0Impl ht (T := tensorPower 0 T) (fun _ => ⟨1, by simp [tensorPower]⟩) (value_ne_zero_node_gt_add h0 0)
    · exact MaxCondition.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorKroneckerProduct, tensorPower]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : SInfData V) := subring_identity_infimum_product_identity hℓ hG hG0Impl (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (a_bound_infimum_product_identity fun z => (div_le_iff₀' hn).2 ?_)) (a_bound_infimum_product_identity fun z => ?_)
  ·
    have h1 := polynomial_bound_s_inf_data_protected_condition_condition hℓ hG hG0Impl ht (value_ne_zero_node_gt_add h0 (n + 1)) ((SInfDataProtectedConditionCondition.eval_eq_sum z).finrank_eq_submodule (n + 1))
    have h2 := imp_mono_subset hℓ hG hG0Impl (of_isomorphic_equiv_of_isomorphic T z.evalEqSum (n + 1)).2
      (value_ne_zero_of_isomorphic (value_ne_zero_node_gt_add h0 _) (value_ne_zero_node_gt_add z.value_ne_zero_s_inf_integral _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 z) hn.le
    have h2 := imp_mono_subset hℓ hG hG0Impl (S := tensorPower (n + 1) (tensorKroneckerProduct T z.evalEqSum)) (T := tensorKroneckerProduct (tensorPower (n + 1) T) (tensorKroneckerProduct z.evalEqSum (tensorPower n z.evalEqSum)))
      ((of_isomorphic_equiv_of_isomorphic T z.evalEqSum (n + 1)).1.trans ((MaxCondition.refl_impl _).kronecker_map_eq_trace
        (MaxCondition.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (value_ne_zero_node_gt_add (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral) _)
    have h3 := polynomial_bound_padic_tensor_valuations hℓ hG hG0Impl (value_ne_zero_node_gt_add h0 (n + 1)) z.value_ne_zero_s_inf_integral ((SInfDataProtectedConditionCondition.eval_eq_sum z).finrank_eq_submodule n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem sum_le_log_infimum_product_identity {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    sInfPolynomial F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := polynomial_lt_s hℓ hG hG0Impl T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 w
  have h2 := sum_le_log_labelled_tensors (F := F) (ℓ := ℓ) (y := y) hG0Impl (fun i => tensorKroneckerProduct (T i) w.evalEqSum) (s := s + ε + F.val (labelledTensor w.evalEqSum y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensorKroneckerProduct, h]))).le)
    (sum_identity_protected_padic_val_rat T w.evalEqSum ▸ value_ne_zero_of_isomorphic h0 w.value_ne_zero_s_inf_integral)
  rw [sum_identity_protected_padic_val_rat] at h1
  linarith

theorem a_bound_exists_polynomial_le {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) :
    sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  a_bound_infimum_product_identity fun z =>
    let ⟨_, hB⟩ := h.exists_polynomial_labelled_tensors z.evalEqSum
    (polynomial_bound_s_inf_data hℓ hG hG0Impl ht h0 z).trans
      (sub_le_sub_right (le_of_forall_gt_imp_ge_of_dense_mul_pos_le hℓ hG hG0Impl hB (value_ne_zero_of_isomorphic h0 z.value_ne_zero_s_inf_integral)) _)

theorem log_card_infimum_product_identity {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct T (equalityTensor (A := M) U)) y =
      sInfPolynomial F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : SInfDataProtectedConditionCondition (equalityTensor (A := M) U) := .exists_eq_succ_of_ne_zero_card_ne_zero U
  rw [← F.log_card_label_space_geometry]
  refine le_antisymm ((add_bound_padic_tensor_valuations hℓ hG hG0Impl ht h0 hU.lam_ne_zero).trans
    (add_le_add le_rfl (polynomial_bound_infimum_product_identity hℓ hG hG0Impl ht hU.valuation_le_mul hU.lam_ne_zero))) (a_bound_infimum_product_identity fun z => ?_)
  have h1 := polynomial_bound_s_inf_data_protected_condition_condition hℓ hG hG0Impl ht h0 (hU.kronecker_map_eq_trace (.eval_eq_sum z))
  have h2 := imp_mono_subset hℓ hG hG0Impl (of_isomorphic_equiv_finrank_bound T (equalityTensor (A := M) U) z.evalEqSum).2
    (value_ne_zero_of_isomorphic h0 (value_ne_zero_of_isomorphic hU.lam_ne_zero z.value_ne_zero_s_inf_integral))
  rw [F.mul _ _ y hU.lam_ne_zero z.value_ne_zero_s_inf_integral] at h1
  linarith

def vleftIdentityLeRfl : GNonnegMonoGNonnegData V where
  val T := sInfPolynomial F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.value_nonneg_label_space_geometry _
  subalgebraBoundGNonnegSSup U := ((polynomialGNonneg F y).subalgebraBoundGNonnegSSup U).trans hG
  mono := a_bound_polynomial_bound_le hℓ hG hG0Impl ht
  leAntisymmKerEq := add_bound_padic_tensor_valuations hℓ hG hG0Impl ht
  pow := mul_identity_infimum_product_identity hℓ hG hG0Impl ht
  sum_le T _ := sum_le_log_infimum_product_identity hℓ hG hG0Impl ht T
  valueNonnegPolynomialLe := a_bound_exists_polynomial_le hℓ hG hG0Impl ht
  unit := log_card_infimum_product_identity hℓ hG hG0Impl ht
end cl

end ArithmeticProofFramework.FlatRealization
