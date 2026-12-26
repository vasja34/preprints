-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ProtectedIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ProjectiveVarietiesConditionSubIsClosedIInter

open AccSumPowTheory



variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def ProtectedConditionProtectedSub (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace ProtectedConditionProtectedSub

theorem equiv_fin_sum_comp {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (hJImpl : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : ProtectedConditionProtectedSub J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), hJImpl, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : ProtectedConditionProtectedSub J H S T) (hJImpl : J ≤ J') (hH : H ≤ H') : ProtectedConditionProtectedSub J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans hJImpl, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem le_mul_of_one_le_right_zero_le_one (h : ProtectedConditionProtectedSub J H S T) (h' : MaxConditionCondition H' T U) : ProtectedConditionProtectedSub J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.log_bound_is_closed_i_inter_prod_p_unit) h'.log_bound_is_closed_i_inter_prod_p_unit)⟩⟩

theorem le_rfl_protected_sub (h : ProtectedConditionProtectedSub J H S T) (h' : MaxCondition T U) : ProtectedConditionProtectedSub J H S U := by
  simpa using h.le_mul_of_one_le_right_zero_le_one (h'.one_pos_height_maximum le_rfl)

theorem intermediate_field_gt (h : ProtectedConditionProtectedSub J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    ProtectedConditionProtectedSub J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(MaxCondition.sub' g fun _ => rfl).le_mul_of_one_le_right_zero_le_one (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, ProtectedConditionProtectedSub (J i) (H i) (S i) (T i)) : ProtectedConditionProtectedSub (∏ i, J i) (∏ i, H i) (integralInProof S) (integralInProof T) := by
  choose n R hn hS hR using h
  refine equiv_fin_sum_comp (fun t : ∀ i, Fin (n i) => integralInProof fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨MaxConditionCondition.integral_in_proof fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [integralInProof, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [integralInProof, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem finrank_eq_submodule (h : ProtectedConditionProtectedSub J H S T) (n : ℕ) : ProtectedConditionProtectedSub (J ^ n) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  simpa [integral_identity_labelled_tensors] using ProtectedConditionProtectedSub.integral_in_proof (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem kronecker_map_eq_trace {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : ProtectedConditionProtectedSub J H S T) (h' : ProtectedConditionProtectedSub J' H' S' T') :
    ProtectedConditionProtectedSub (J * J') (H * H') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine equiv_fin_sum_comp (fun t : Fin n × Fin n' => tensorKroneckerProduct (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.kronecker_map_eq_trace (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensorKroneckerProduct, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensorKroneckerProduct, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.log_bound_is_closed_i_inter_prod_p_unit)

variable [Nonempty V]

theorem z_x_condition_trans {A : Type} [Fintype A] [DecidableEq A] (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ ProtectedConditionProtectedSub (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.exists_card_pos_card
  obtain ⟨R, hS, hR⟩ := h.exists_span_univ
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, expLeY ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => value_nonneg_approx _
  have expDyadicCycleSpan : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, expLeY ((q : ℚ)⁻¹ • R a), by linarith, equiv_fin_sum_comp (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => expLeY ((q : ℚ)⁻¹ • R a)) (fun _ _ => value_nonneg_approx _) (mem_univ a)
    linarith [single_le_sum_abs_nonneg_le ((q : ℚ)⁻¹ • R a) x]

theorem matrix_identity_protected_sub (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ ProtectedConditionProtectedSub (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine z_x_condition_trans ((IsRationalTensorRestriction.mv_polynomial_identity S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : IsRationalTensorRestriction (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := IsRationalTensorRestriction.prod_gt_of_isomorphic (fun _ _ => 1) hT
  exact IsRationalTensorRestriction.trans (IsRationalTensorRestriction.sub' (fun _ x => (x, ())) fun x => by simp [tensorKroneckerProduct]) ((IsRationalTensorRestriction.refl_impl _).kronecker_map_eq_trace h1)

theorem valuation_eq_pow (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (hJImpl : (J : ℝ) ≤ Real.exp (η * m))
    (h : IsRationalTensorRestriction (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, ProtectedConditionProtectedSub (K * Real.exp (η * n)) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := z_x_condition_trans h
  obtain ⟨H₀, memSpanPair, h₀⟩ := matrix_identity_protected_sub S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le memSpanPair hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := add_eq_mul_approx l m r S
  have hZImpl : MaxCondition (tensorKroneckerProduct (tensorPower r T) (tensorPower l (tensorPower m T))) (tensorPower (l * m + r) T) :=
    ((of_isomorphic_equiv_protected_condition _ _).1.trans ((of_isomorphic_equiv T l m).2.kronecker_map_eq_trace (MaxCondition.refl_impl _))).trans (single_eq_mul T _ _).2
  refine ((((h₀.finrank_eq_submodule r).kronecker_map_eq_trace (h₁.finrank_eq_submodule l)).le_rfl_protected_sub hZImpl).intermediate_field_gt (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg hJImpl l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end ProtectedConditionProtectedSub

end ArithmeticProofFramework.ProjectiveVarietiesConditionSubIsClosedIInter
