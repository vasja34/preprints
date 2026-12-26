-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CardBound

@[expose] public section

open Finset

namespace ArithmeticProofFramework

open AccSumPowTheory



variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : MemConstMaxMaxData}

omit [∀ v, Fintype (X v)] in
theorem MemExpCondition.a_eq_zero {S : (∀ v, X v) → ℚ} (h : MemExpCondition O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, hZImpl⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have hAevalEqPow : tensorPower (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [tensorPower]
  have hz := hZImpl fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [hAevalEqPow] at hz
  simp only [card_labelled_tensor, applyTensorMaps, mul_zero, tensorPower, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem exp_gt_finrank_bound_iff_to_subring {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : MemExpCondition O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.ChainLiftValidData fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower k S) (tensorPower k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := value_nonneg_approx T
  refine ⟨r + expLeY T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (MemConstMaxMaxData.ChainLiftValidData.eval_iff (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have hk0Impl : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (card_in_proof_card_bound _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((pow_le_exp_sub_protected ht k).trans (by gcongr; linarith))
    rw [card_identity_approx, Nat.cast_pow]
    refine (pow_le_exp_sub_protected hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem OrderDualCondition.exists_integral_condition {S T R : (∀ v, X v) → ℚ} (hA : OrderDualCondition T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : MemExpCondition O S T) : MemExpCondition O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := exp_gt_finrank_bound_iff_to_subring hT h0 h
  have hρ := value_nonneg_approx R
  refine MemExpCondition.dep_gt_const_le hTR (r + expLeY R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + expLeY R) (by linarith)).dep_gt
    ((O.const_le 1).dep_gt (O.const_le (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := CardAccCondition.acc_card (θ := θ) (acc := 0) (S := tensorPower n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => cardBoundLabelSpaceGeometry n k S R)
    (c := fun _ => θ) (fun x => by simp [add_eq_card_bound, mul_sum])
    fun k => hA.acc_exp hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (mul_le_exp (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem integral_membership {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_piecewise {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (idealMvPowerSeriesFinrankBoundIffToSubring : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (addMembership : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, MemExpCondition O (S i) (T i)) :
    MemExpCondition O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, MemExpCondition O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact MemExpCondition.z_x_condition_trans (integral_membership _ (hint _)) (by simpa using IsRationalTensorRestriction.refl_impl _)
    | insert j s hj ih =>
      refine ih.trans (integral_membership _ (hint _)) ?_
      have hrestImpl : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := integral_membership univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrestImpl] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrestImpl,
        piecewise_eq_of_notMem _ _ _ hj]
      refine OrderDualCondition.exists_integral_condition ⟨fun v x => μ v x = some j, addMembership j, fun x hx v hvImpl => ?_⟩ (hT j).1 (hT j).2
        (integral_membership _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((addMembership i x hx v).symm.trans hvImpl))
      · exact Option.some_ne_none j (hvImpl.symm.trans (idealMvPowerSeriesFinrankBoundIffToSubring i x hx v))
  simpa using key univ

def finrankBoundIffToSubring {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem apply_ite_cast_finrank_bound_iff_to_subring : MaxCondition (finrankBoundIffToSubring o g S) S :=
  MaxCondition.intermediate_field_gt (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [finrankBoundIffToSubring, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem o_identity_finrank_bound_iff_to_subring {z : ∀ v, Option ι × A v} (h : finrankBoundIffToSubring o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun hvImpl => h (ite_eq_right fun hallImpl => hvImpl (hallImpl v))

theorem ite_eq_left_gt (a : ∀ v, A v) : finrankBoundIffToSubring o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem integral_is_empty_or_nonempty {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, MemExpCondition O (S i) (T i)) : MemExpCondition O (∑ i, S i) (sumMemSubmodule T) := by
  have hD : Integral (sumMemSubmodule T) := Integral.sum_mem_submodule fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact MemExpCondition.z_x_condition_trans hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => finrankBoundIffToSubring none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => finrankBoundIffToSubring (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => apply_ite_cast_finrank_bound_iff_to_subring.valuation_le_mul (hT i).1
  have back : ∀ i, IsRationalTensorRestriction (T i) (T' i) := fun i =>
    IsRationalTensorRestriction.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', ite_eq_left_gt, Function.update_self]
  have main : MemExpCondition O (∑ i, S' i) (∑ i, T' i) :=
    integral_piecewise (fun _ z => z.1) (fun i => apply_ite_cast_finrank_bound_iff_to_subring.valuation_le_mul (hS i))
      (fun i => ⟨hT' i, (back i).lam_ne_zero (hT i).2⟩) (fun _ _ => o_identity_finrank_bound_iff_to_subring) (fun _ _ => o_identity_finrank_bound_iff_to_subring)
      fun i => ((h i).z_x_condition_protected_integral (hT' i) (back i)).inl_le_rfl_isomorphic (hT' i) apply_ite_cast_finrank_bound_iff_to_subring.finrank_bound
  refine (main.z_x_condition_protected_integral hD (IsRationalTensorRestriction.order_dual_in_proof fun i => apply_ite_cast_finrank_bound_iff_to_subring.finrank_bound)).inl_le_rfl_isomorphic hD ?_
  refine IsRationalTensorRestriction.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', ite_eq_left_gt]

theorem comap_identity_hq {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, MemExpCondition O (S i) (T i)) :
    MemExpCondition O (∑ i, S i) (sumMemSubmodule T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := c_ne_nat_abs (comapIdentityProdConstOneEmpty u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (integral_is_empty_or_nonempty (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).step_condition q).step_condition (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem exists_integral_condition {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : MemExpCondition O S (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) T)) (h' : MemExpCondition O S' (tensorKroneckerProduct (equalityTensor (A := Fin J') univ) T)) :
    MemExpCondition O (S + S') (tensorKroneckerProduct (equalityTensor (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, MemExpCondition O R (tensorKroneckerProduct (equalityTensor (A := Fin 0) univ) T) → R = 0 := fun hR =>
    MemExpCondition.a_eq_zero (Subsingleton.elim (tensorKroneckerProduct (equalityTensor (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := comap_identity_hq (S := fun b => cond b S S') (T := fun b => tensorKroneckerProduct (equalityTensor (A := A b) univ) T)
    (fun b => ⟨(integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hT, value_ne_zero_of_isomorphic (ne_iff_arbitrary _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.z_x_condition_protected_integral ((integral_in_proof_of_isomorphic _).kronecker_map_eq_trace hT) (MaxCondition.finrank_bound ?_)
  obtain ⟨D, hD, hres⟩ := sum_identity_of_isomorphic fun b => tensorKroneckerProduct (equalityTensor (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).exists_span_univ
  have hsplit : sumMemSubmodule (fun b => tensorKroneckerProduct (equalityTensor (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (MaxCondition.mpr_in_proof fun p : Σ b, A b => hRT p.1 p.2).trans ((embedding_nonempty_of_card_le univ (by simp [A])).kronecker_map_eq_trace (MaxCondition.refl_impl T))

end OrderDual

end ArithmeticProofFramework
