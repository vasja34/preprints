-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.Approx

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open AccSumPowTheory



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : MemConstMaxMaxData} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem MemExpCondition.z_x_condition_trans (hT : Integral T) (h : IsRationalTensorRestriction S T) : MemExpCondition O S T := by
  obtain ⟨H, h⟩ := h.exists_card_pos_card
  have hH := zero_le_one.trans h.log_bound_is_closed_i_inter_prod_p_unit
  refine MemExpCondition.dep_gt_const_le hT (H + expLeY S) fun η hη => (O.const_le 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + expLeY S) * n) :=
    (pow_le_exp_sub_protected hH n).trans (by gcongr; linarith [value_nonneg_approx S])
  have h2 : expLeY (tensorPower n S) ≤ Real.exp ((H + expLeY S) * n) := (exp_bound_approx n S).trans (by gcongr; linarith)
  exact (((h.finrank_eq_submodule n).mono h1).acc_in_proof_right (fun x => (single_le_sum_abs_nonneg_le _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem MemExpCondition.trans (hU : Integral U) (h : MemExpCondition O S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have hb0Impl : 0 ≤ b := Nat.cast_nonneg _
  refine MemExpCondition.dep_gt_const_le hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (MemConstMaxMaxData.ChainLiftValidData.mul_gt_quadratic_le_exp_of_nonneg_exp (MemConstMaxMaxData.ChainLiftValidData.dep_gt (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨shortLogBound, h, h'⟩ θ
  obtain ⟨J, hJImpl, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_identity_approx, Nat.cast_pow]
    exact pow_le_exp_sub_protected hb0Impl n
  have key := CardAccCondition.acc_card (S' := fun j => card_labelled_tensor (A j) (tensorPower n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).card_labelled_tensor (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans shortLogBound
  have hMulEqLeMulOfOneLeLeftProtectedIntegral : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have existsCongr : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have hValueNonnegLogBound : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right hJImpl (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_bound_quadratic_le_exp_of_nonneg_exp (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right hJImpl (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem MemExpCondition.step_condition (h : MemExpCondition O S T) (c : ℚ) : MemExpCondition O (c • S) T := by
  refine fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJImpl, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, hJImpl, A, e, W, fun x => ?_⟩
  have : tensorPower n (c • S) x = c ^ n * tensorPower n S x := by simp [tensorPower, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem MemExpCondition.inl_le_rfl_isomorphic (hU : Integral U) (h : IsRationalTensorRestriction S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨q, hq, hT⟩ := c_ne_nat_abs T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (MemExpCondition.z_x_condition_trans hT (h.trans h1)).trans hU (h'.step_condition q)

theorem MemExpCondition.z_x_condition_protected_integral (hU : Integral U) (h : MemExpCondition O S T) (h' : IsRationalTensorRestriction T U) : MemExpCondition O S U :=
  h.trans hU (MemExpCondition.z_x_condition_trans hU h')

protected theorem MemExpCondition.kronecker_map_eq_trace (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : MemExpCondition O S T) :
    MemExpCondition O (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  have hu := value_nonneg_approx U
  refine fun η hη => (MemConstMaxMaxData.ChainLiftValidData.mul_gt_quadratic_le_exp_of_nonneg_exp (h η hη) (K := 1 + expLeY U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, hJImpl, hA⟩ := hn θ
  have h1 := hA.kronecker_map_eq_trace (hU.finrank_eq_submodule n) fun z => (single_le_sum_abs_nonneg_le _ z).trans (exp_bound_approx n U)
  refine ⟨J, hJImpl, (h1.rename _ _ (equiv_identity_approx n S U) (equiv_identity_approx n T U)).mono ?_⟩
  have : expLeY U * n ≤ expLeY U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem MemExpCondition.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : MemExpCondition O S T) :
    MemExpCondition O (push f S) (push f T) := by
  refine fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJImpl, hA⟩ := hn θ
  exact ⟨J, hJImpl, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem MemExpCondition.finrank_eq_submodule (h : MemExpCondition O S T) (k : ℕ) : MemExpCondition O (tensorPower k S) (tensorPower k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact MemExpCondition.z_x_condition_trans (fun _ => ⟨1, by simp [tensorPower]⟩) (IsRationalTensorRestriction.sub' (fun _ _ => Fin.elim0) fun _ => by simp [tensorPower])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (MemConstMaxMaxData.ChainLiftValidData.eval_iff (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, hJImpl, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, hJImpl.trans_eq ?_, (hA.rename _ _ (mul_identity_approx n k S) (mul_identity_approx n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem card_acc_protected_integral {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, CardAccCondition θ acc J H (tensorPower l (tensorPower m S)) T) (θ : ℝ) :
    CardAccCondition θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (tensorPower (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := add_eq_mul_approx l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := CardAccCondition.acc_card (θ := θ) (acc := 0) (S := tensorPower (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * tensorPower r S x₀) (fun x => ?_) fun x₀ => (h _).intermediate_field_gt (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_identity_approx, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, hvImpl])]
      simp

theorem MemExpCondition.univ_value_nonneg (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      MemExpCondition O (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) : MemExpCondition O S T := by
  have ht := value_nonneg_approx T
  refine MemExpCondition.dep_gt_const_le hT (expLeY T) fun η hη => ?_
  have existsCongr : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, hJImpl, h⟩ := h _ existsCongr
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have inlInr : 0 ≤ N := by positivity
  refine ((MemConstMaxMaxData.ChainLiftValidData.eval_iff (h _ existsCongr) (K := 4 * m) (by linarith)).dep_gt
    ((O.const_le N).dep_gt (O.const_le (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨shortLogBound, h⟩, hNBoundSLePolynomial, hCardBoundProtectedIntegral⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hmC : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have hcrImpl : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have hSumEqZero : ∀ θ, CardAccCondition θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (expLeY T * n)) (tensorPower l (tensorPower m S)) (tensorPower n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : SignTypeCardCondition θ _ J' (tensorPower l (tensorPower m S)) (tensorKroneckerProduct (equalityTensor (A := Fin l → Fin J) univ) (tensorPower l (tensorPower m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [equiv_identity_approx, Equiv.apply_symm_apply, univ_mem_univ_approx]
    have h2 : expLeY (tensorPower l (tensorPower m T)) ≤ Real.exp (expLeY T * (l * m : ℕ)) := by
      rw [pow_identity_approx, pow_identity_approx, ← pow_mul']
      exact pow_le_exp_sub_protected ht _
    have h3 : MaxConditionCondition (expLeY T ^ r) (tensorPower l (tensorPower m T)) (tensorPower n T) := by
      simpa [hn] using (of_isomorphic_equiv T l m).2.le_mul_of_one_le_right_zero_le_one (MaxConditionCondition.exists_eq_add_of_le_ne_iff hT h0 (single_le_sum_abs_nonneg_le T) (Nat.le_add_right _ r))
    refine ((h1.univ_acc (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) existsCongr.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg hJImpl l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_sub_protected ht r) (Real.exp_pos _).le
  refine (card_acc_protected_integral hSumEqZero θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hcrImpl.trans (hNBoundSLePolynomial.trans (exp_bound_real _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' existsCongr] at hCardBoundProtectedIntegral
    refine (mul_le_mul_of_nonneg_right (hcrImpl.trans (hCardBoundProtectedIntegral.trans (exp_bound_real _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem TensorValuation.DistLeAdd.le {P : Type} {F : TensorValuation P} (hF : F.DistLeAdd O) (hT : Integral T) (h0 : T ≠ 0) (h : MemExpCondition O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := hF S T y hS hT hS0 h0 h

end ArithmeticProofFramework
