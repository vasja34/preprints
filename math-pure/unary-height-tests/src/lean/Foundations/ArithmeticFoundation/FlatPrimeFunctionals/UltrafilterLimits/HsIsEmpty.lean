-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.HaCastNeZeroEq
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open HsNeIffTheory ArbitraryCatTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem LocalImpl.move {x : PartitionPath BinaryIndex} (hx : LocalImpl I E x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    LocalImpl I E (x.move g) := local_move hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem card_bound_hs_is_empty {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupInl φ s' I j ≤ sSupInl φ s I j + c) :
    cardSSup φ s' I j L ≤ cardSSup φ s I j L + Fintype.card ρ * c := by
  rw [cardSSup, cardSSup, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem is_empty_or_nonempty_eq {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → sSupInl φ s' I j = sSupInl φ s I j) :
    cardSSup φ s' I j L = cardSSup φ s I j L := by
  rw [cardSSup, cardSSup, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem card_identity_hs_is_empty [Nonempty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (L : ℝ) : sSupInl φ s I j =
    cardSSup φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j) := by
  rw [cardSSup, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : FlatVleftIntegralUltrafilterData F I E)

private theorem FlatVleftIntegralUltrafilterData.value_eq_zero_hs_is_empty [IsEmpty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : Φ.q s = 0 :=
  a_eq_b_log_bound (Φ.tendsto_gt_ultrafilter hs) tendsto_const_nhds (.of_forall fun _ => by simp [cardSSup])

private theorem FlatVleftIntegralUltrafilterData.add_identity_hs_is_empty {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.directSum s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.value_eq_zero_hs_is_empty hs, zero_add]
    refine a_eq_b_log_bound (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs')) (Φ.tendsto_gt_ultrafilter hs')
      ((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp => is_empty_or_nonempty_eq (by simp) fun _ => ?_)
    rw [← cast_eq_inr_injective_eq _ s (value_ne_zero_block_determinants hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.value_eq_zero_hs_is_empty hs', add_zero]
    refine a_eq_b_log_bound (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs')) (Φ.tendsto_gt_ultrafilter hs)
      ((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp => is_empty_or_nonempty_eq (by simp) fun _ => ?_)
    rw [← cast_eq_inl_injective_eq _ s' (value_ne_zero_block_determinants hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace FlatVleftIntegralUltrafilterData
variable (Φ : FlatVleftIntegralUltrafilterData F I E)

theorem hs_card : MatrixIsAdmissibleCondition I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' hvImpl hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.value_eq_zero_hs_is_empty hs').trans (Φ.value_eq_zero_hs_is_empty hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := mul_bound_in_proof_log_bound Φ (e_pos_in_proof_log_bound hs)
  refine a_le_b_log_bound (Φ.tendsto_gt_ultrafilter hs') (Φ.tendsto_gt_ultrafilter hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine card_bound_hs_is_empty hc fun _ => (log_bound_ha_cast_ne_zero_eq _ p q hvImpl hq (value_ne_zero_block_determinants hs) (value_ne_zero_block_determinants hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem hs_le_of_tendsto_of_tendsto : MatrixIsAdmissibleConditionUltrafilterFlat I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := is_admissible_in_proof_lim_valid hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_gt_ultrafilter hsum) (Φ.tendsto_gt_ultrafilter hu)
    (((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using card_bound_hs_is_empty (c := 0) rfl fun _ =>
    (inl_inr_sum_sum_type_le (Φ.Φ p) s u s' (value_ne_zero_block_determinants hsum) hp.2).trans_eq (add_zero _).symm

theorem hs_move : EquivPermConditionUltrafilterFlat I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.mapLabels (PartitionPath.move g)).IsAdmissible (LocalImpl I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine a_eq_b_log_bound (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hm hs')) (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs'))
    ((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp => is_empty_or_nonempty_eq rfl fun hρ => move_identity_ha_cast_ne_zero_eq _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (value_ne_zero_block_determinants hs), .inr (value_ne_zero_block_determinants hs')]

theorem matrix_gt_hs_is_empty : IsAdmissibleLocalConditionUltrafilterLimits I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.add_identity_hs_is_empty hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := add_bound_log_bound Φ (e_pos_in_proof_log_bound hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine a_le_b_log_bound (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs')) ((Φ.tendsto_gt_ultrafilter hs).add (Φ.tendsto_gt_ultrafilter hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [value_pos_eventually_curry_iff_tendsto_nhds #I, hK, hK', tendsto_gt_filter.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have hL0Impl : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_bound_block_determinants (Φ.Φ p) (value_ne_zero_block_determinants hs) (value_ne_zero_block_determinants hs') hp.2 (hL0Impl.trans_le hG)
  rw [card_identity_hs_is_empty _ s _ p.1, card_identity_hs_is_empty _ s' _ p.1] at h
  have h3 := log_bound_ultrafilter_limits hL0Impl hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [cardSSup, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem le_antisymm_matrix_gt : IsAdmissibleLocalConditionDecidableEq I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.matrix_gt_hs_is_empty s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.add_identity_hs_is_empty hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := add_bound_log_bound Φ (e_pos_in_proof_log_bound hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_gt_ultrafilter hs).const_mul 2) (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs))
    (((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := univ_identity_block_determinants (Φ.Φ p) (value_ne_zero_block_determinants hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [sSupInl, sSupInl, univ_identity_log_bound Φ hp.1] at h
  simp only [cardSSup, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem hs_mono {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : IsAdmissibleLocalConditionUltrafilterFlatUltrafilterLimits I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact a_eq_b_log_bound (Φ.tendsto_gt_ultrafilter hs') (Φ.tendsto_gt_ultrafilter hs) ((value_pos_eventually_curry_iff_tendsto_nhds #I).mono fun p hp =>
    is_empty_or_nonempty_eq rfl fun _ => ha_cast_ne_zero_eq _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (value_ne_zero_block_determinants hs)
      (value_ne_zero_block_determinants hs') hp.2)

end FlatVleftIntegralUltrafilterData
end ArithmeticProofFramework.FlatRealization
