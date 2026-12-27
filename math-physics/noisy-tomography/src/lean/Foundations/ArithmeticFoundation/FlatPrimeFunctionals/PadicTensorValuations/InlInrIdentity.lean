-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.MulLeLog
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.HiSumFilterNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}



omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem inl_identity_inl_inr_identity (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : inlLocal s I E j = fun v a => inlInlInr s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem value_ne_zero_inl_inr_identity [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) {j : ℕ} (hj : #I ≤ j) :
    tendstoGtElimDistinct s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := UniformDyadicSample.nonempty_of_is_pushforward hj
  refine Function.ne_iff.2 ⟨inlLab s I E j r i ω, ?_⟩
  simp [inl_lab_identity, hi]

theorem integral_in_proof_inl_inr_identity (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : Integral (tendstoGtElimDistinct s I E j) := ioc_eq_exp

theorem inl_inr_identity_filtered_column_system {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ} (h : moveCarrier s I E j n τ ≠ 0) :
    ∑ i, inlInrCard τ i = n ∧ ∑ r, inlInrPadicTensorValuations τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_cm_field_properties h
  exact ⟨ho.scalar_column_image ▸ sum_eq_n i, ho.row ▸ sum_eq_n r⟩

private def dimCondition (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem value_nonneg_inl_inr_identity (E : Finset ℝ) : 0 ≤ dimCondition E := sum_nonneg fun _ _ => abs_nonneg _

private theorem e_bound_inl_inr_identity {e : ℝ} (he : e ∈ E) : e ≤ dimCondition E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem flat_bound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.vleft (inlInrLocal E j L) ∧ Flat.vleft (inlInrLocal E j L) ≤ L + K * derivMemW j := by
  refine ⟨Real.pi * dimCondition E, fun j L hL => ?_⟩
  have hd : dist (0 : EuclideanPlane) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (inlInrLocal E j L)).isBounded
  have hδ : 0 ≤ dimCondition E * derivMemW j := mul_nonneg (value_nonneg_inl_inr_identity E) (value_pos_tag_condition j).le
  rw [vleft_eq_range]
  refine ⟨hd.ge.trans (dist_bound_exists_flat hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := add_bound_exists_flat (K := Set.range (inlInrLocal E j L)) (Set.finite_range ![(0 : EuclideanPlane), !₂[0, L]]).isBounded hδ ?_
  · rwa [← vleft_eq_range ![(0 : EuclideanPlane), !₂[0, L]], vleft_eq_dist, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [inlInrLocal] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [inlInrLocal] using hδ⟩
  · have he : 0 ≤ e * derivMemW j := mul_nonneg (hE e e.2).le (value_pos_tag_condition j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (e_bound_inl_inr_identity e.2) (value_pos_tag_condition j).le)⟩
    simp [inlInrLocal, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section normLeEval
variable {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

private theorem subgroup_equiv_gt_inl_inr_identity (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (dimCondition E * derivMemW j)
      (subgroupEquivTypePerm (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := c_m_field_properties_pow_le_log hn h
  exact subgroup_equiv_gt (fun c => (hs.1 c).2.1.mono) (value_nonneg_inl_inr_identity E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, e_bound_inl_inr_identity he⟩) h

private theorem log_bound_inl_inr_identity (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) : logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl false) ≤
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (log_bound_move_carrier hn h).trans (add_le_add_left (mul_le_log_pow_le_log h) _)

private def logCardInlInrIdentity (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  dimCondition E ^ 2 * (2 * (Real.log (Fintype.card (MatrixAckData I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem log_card_nonneg : 0 ≤ logCardInlInrIdentity ρ κ I E := by
  unfold logCardInlInrIdentity
  positivity

private theorem log_le_log_card (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (b : Bool) :
    logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl b) * (dimCondition E * derivMemW j) ^ 2 ≤ logCardInlInrIdentity ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl b) ≤
      n * (submoduleRatFunc I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [log_bound_move_carrier hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [log_bound_linarith hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (submoduleRatFunc I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * derivMemW j ^ 2 ≤
      2 * (Real.log (Fintype.card (MatrixAckData I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [pow_le_log_padic_tensor_valuations I j, mul_le_mul_of_nonneg_left (pow_bound_in_proof_pow_le_log j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (dimCondition E)))
  rw [logCardInlInrIdentity]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (dimCondition E * derivMemW j))]

private theorem ioi_log_le_inl_inr (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) ≤
      ∑ c, inlInrCard τ c * ioiLogUniv (s.x c) I j + dimCondition E * Real.log (Fintype.card κ) * n :=
  mul_le_log_padic_tensor_valuations (fun c => (hs.1 c).2.1) (value_nonneg_inl_inr_identity E) (fun _ => e_bound_inl_inr_identity) hn h

private theorem log_distinct_inl_inr_identity (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
    n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j - D ≤ f →
    SecNilIsNilpotentSecData (moveCarrier s I E j n τ) (inlInrLocal E j L) (f - 1)
      (logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have hMc : 0 ≤ dimCondition E * c := mul_nonneg (value_nonneg_inl_inr_identity E) hc
  have hq := log_card_nonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (dimCondition E * c + c + logCardInlInrIdentity ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have intermediateFieldAdjoinVleftIdentityLeRfl := (subgroup_equiv_gt_inl_inr_identity hs hn h).maximal_ideal_identity (D := D + dimCondition E * c * n + 1) hL (by positivity) (by positivity)
    (log_bound_inl_inr_identity hn h) (log_le_log_card hn h)
  rw [← inl_inr_identity_type_perm] at intermediateFieldAdjoinVleftIdentityLeRfl
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (log_bound_linarith hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (vleft_nonneg k)) _)
    (intermediateFieldAdjoinVleftIdentityLeRfl G (by linarith [ioi_log_le_inl_inr hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg hMc hc) hq)]

end normLeEval

theorem polynomial_distinct {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 →
    G.val (labelledTensor (moveCarrier s I E j n τ) (inlInrLocal E j L)) ≤
      n * L * (submoduleRatFunc I j + ∑ r, Real.negMulLog (inlInrPadicTensorValuations τ r / n)) +
        ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + dimCondition E * Real.log (Fintype.card κ) + logCardInlInrIdentity ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [inl_inr_identity_type_perm]
  linarith [(subgroup_equiv_gt_inl_inr_identity hs hn h).polynomial_le_inl G hL, log_bound_inl_inr_identity hn h, ioi_log_le_inl_inr hs hn h,
    log_le_log_card hn h false, mul_le_mul_of_nonneg_left (log_le_neg_mul_log hn h) (zero_le_one.trans hL)]

open Classical in
private theorem log_le_add_inl_inr_identity (C : LiouvilleFlatCertificate) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.vleft y) (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - 1) (logEquivPermRangeChainData T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ (Flat.vleft y) T y) ≤ h + j :=
  log_le_add_padic_tensor_valuations C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy intermediateFieldAdjoinVleftIdentityLeRfl (fun a => hh a _ (by simp)) S hS

theorem inl_inr_identity_padic_tensor_valuations (C : LiouvilleFlatCertificate) {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
      n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j - D ≤
        C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInrLocal E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = inlInrPadicTensorValuations τ r) ∧
        (∀ i, ∑ r, π r i = inlInrCard τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInrLocal E j L)) -
          sInfPolynomial C.F.toTensorValuation ℓ (Flat.vleft (inlInrLocal E j L)) (moveCarrier s I E j n τ) (inlInrLocal E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (inlInrPadicTensorValuations τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, intermediateFieldAdjoinVleftIdentityLeRfl⟩ := log_distinct_inl_inr_identity hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, mulLeAdd⟩ := inl_le_exp_hi_sum_filter_ne_zero hn h
  have hν (a : ρ) : ∑ c, valuationLtOneMatrix r i a c = inlInrPadicTensorValuations τ a := (sum_identity_log_le_finrank r i a).trans (congrFun ho.row a)
  refine ⟨valuationLtOneMatrix r i, fun a c h0 => b_distinct.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_identity_congr_fun r i c).trans (congrFun ho.scalar_column_image c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := c_m_field_properties_pow_le_log hn h
  obtain ⟨_, hV⟩ := flat_bound (hs.1 c).2.2.1
  have hL0Impl : 0 < L := by linarith
  have hA := log_le_add_inl_inr_identity C integral_in_proof_scalar_column_image h (by positivity) (hL0Impl.trans_le (hV j L hL0Impl.le).1)
    (intermediateFieldAdjoinVleftIdentityLeRfl j n L D _ τ hL hn hD h hf) mulLeAdd S hS
  have differentiableOnEqExp : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have hrestImpl : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [logNegMulLogPadicTensorValuations, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end ArithmeticProofFramework.FlatRealization
