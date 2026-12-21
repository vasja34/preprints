-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.LogCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]

private theorem is_compact_le_add (C : LiouvilleFlatCertificate) (L : List (LabelledTensor EuclideanPlane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  change IsCompact (C.K ∩ {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_gt_flat_hg l) continuous_const

omit [DecidableEq V] in
private theorem sum_pos_log_bound (y : V → EuclideanPlane) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem sum_le_one_log_bound (y : V → EuclideanPlane) (m : ℕ) (s : LeadInlCarrier V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • IntegralFlatTheory.flatDetGtFromBlocks y m s‖ ≤ 1 := by
  have hρ := sum_pos_log_bound y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_le_sum_node_dite_eq_right y s.1).trans (by gcongr; linarith)

private theorem log_bound_private {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (extLogBound : M ≤ B) (hφ : φ * M ≤ D * B) (hConstantCoeffEqZero : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have realLogBound : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans extLogBound
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (extLogBound.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg realLogBound hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem mul_le_max_log_bound {A f completionIdentity ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (hMatrixBound : 8 * ε ≤ completionIdentity) (hf : completionIdentity ≤ f)
    (he : e ≤ ε * A) (heImpl : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - completionIdentity + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left hMatrixBound hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem log_bound_padic_tensor_valuations (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : OrdUpdateCondition T ord h) {specCommRingCatVleftIdentityLeRfl c : ℝ} (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl)
    (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCatVleftIdentityLeRfl) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, EvalElimCondition v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (labelledTensor (U ℓ) y) ≤ C.F.val (labelledTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.vleft y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases hallImpl : ∀ ℓ ∈ S, U ℓ = 0
  · have := IntegralFlatTheory.log_le_h hT h0 hh hS fun ℓ hℓ x => by simpa [hallImpl ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.vleft y * Real.log 4 := mul_nonneg (vleft_nonneg y) (Real.log_nonneg (by norm_num))
  have hValueNonnegLogBound : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.vleft y * Real.log 4 ≤ C.F.val (labelledTensor T y) := by
    obtain ⟨ℓ, hℓ, hNeInProof⟩ := by simpa only [not_forall] using hallImpl
    linarith [(hU ℓ hℓ).2.2 hNeInProof, C.F.value_nonneg_labelled_tensor (labelledTensor (U ℓ) y), mul_le_of_le_one_left hValueNonnegLogBound.le hκ.2.le]
  obtain ⟨ε, hε, hPowIdentityLogBound, hMatrixBound⟩ : ∃ ε > 0, ε ≤ specCommRingCatVleftIdentityLeRfl ∧ 8 * ε ≤ κ * η - Flat.vleft y * Real.log 4 :=
    ⟨min specCommRingCatVleftIdentityLeRfl ((κ * η - Flat.vleft y * Real.log 4) / 8), lt_min hValueNonnegVleftIdentityLeRfl (by linarith), min_le_left _ _,
      by linarith [min_le_right specCommRingCatVleftIdentityLeRfl ((κ * η - Flat.vleft y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.sub_bound_flat_hg (labelledTensor T y) hε
  have hρ := sum_pos_log_bound y
  have hn₁ := IntegralFlatTheory.one_le_log_card (EvalElimCondition := EvalElimCondition) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * IntegralFlatTheory.logCardPadicTensorValuations EvalElimCondition Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * IntegralFlatTheory.logCardPadicTensorValuations EvalElimCondition Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, measureOfNormedAddCommGroupContinuous, hDivPosIdentityLogBound, hcov⟩ := IntegralFlatTheory.space_ne_zero h0 y hR hc (is_compact_le_add C L δ) (s := C.F.val (labelledTensor T y) - 2 * ε)
    (fun G hG => intermediateFieldAdjoinVleftIdentityLeRfl G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, differentiableOnEqExp⟩ := IntegralFlatTheory.log_strict_bound (Flat.vleft (IntegralFlatTheory.flatDetGtFromBlocks y m)) hε hDivPosIdentityLogBound r
  obtain ⟨a, ha, hvalImpl⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := hvalImpl C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have extLogBound : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have onePointLogBound : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (LeadInlCarrier V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_bound_node_dite_eq_right (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (LeadInlCarrier V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have ht0Impl : 0 < t := by positivity
  obtain ⟨H, happ⟩ := IntegralFlatTheory.exists_polynomial_log_card (C.homogeneous _ C.mem) hT h0 y hh hR hS hU hValueNonnegLogBound.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) ht0Impl.le differentiableOnEqExp (log_bound_private (C := C₀) hM extLogBound hφ (by positivity) (by positivity) onePointLogBound hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (labelledTensor T y) - 2 * ε)) _ _ S
    (Integral.sum_mem_submodule fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integral_in_proof_polynomial_le_card hT hθ)
    ((MaxCondition.sub_in_proof_of_isomorphic a i₀).finrank_bound.lam_ne_zero (ha i₀).2) (sum_le_one_log_bound y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le onePointLogBound hn₁)) (IntegralFlatTheory.polynomial_in_proof_log_card a hr _) hS
    (fun G hG logMaxLogBound => by
      obtain ⟨i, hi⟩ := hvalImpl G ⟨hG, logMaxLogBound⟩
      refine le_trans ?_ (C.homogeneous G hG (labelledTensor (sumMemSubmodule a) (IntegralFlatTheory.flatDetGtFromBlocks y m)) t ht0Impl.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.is_empty_or_nonempty_finrank_bound_le a _ i)) ht0Impl.le) happ
  refine mul_le_max_log_bound (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε hMatrixBound hf ?_
    (e' := t * (Flat.vleft (IntegralFlatTheory.flatDetGtFromBlocks y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * IntegralFlatTheory.logCardPadicTensorValuations EvalElimCondition Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (vleft_nonneg _)).trans (differentiableOnEqExp ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) extLogBound)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) ht0Impl.le).trans_eq (by ring)

end ArithmeticProofFramework.FlatRealization
