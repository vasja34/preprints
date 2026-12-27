-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.EventuallyCurryIffTendstoNhds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section context
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem is_admissible_in_proof_lim_valid {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible Q)
    (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem local_aeval_iff (hE : ∀ a ∈ E, 0 < a) : LocalImpl I E PartitionPath.zero :=
  ⟨⟨⟨∅, ElimCondition.aeval_iff_elim_inr⟩, fun t ht => by rw [ElimCondition.aeval_iff_eq_bot, ite_eq_left ht]⟩,
    ElimCondition.mono_finite ElimCondition.aeval_iff_elim_inr (empty_subset _), hE, fun s t hs hst _ => by
      rw [ElimCondition.aeval_iff_eq_bot, ElimCondition.aeval_iff_eq_bot, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem aeval_iff_eq_x_x_context (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x := funext fun t => by
  rw [PartitionPath.add, ElimCondition.aeval_iff_eq_bot]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem FlatVleftIntegralUltrafilterData.vleft_identity_x_context (Φ : FlatVleftIntegralUltrafilterData F I E) (p : ℕ × ℕ) : InlVleftCondition (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.aevalIdentityIdentityUltrafilterFlat p S).trans (F.vleft_identity _)

private theorem FlatVleftIntegralUltrafilterData.tendsto_gt_card_s_sup {I₁ I₂ : Finset BinaryIndex} (hd : Disjoint I₁ I₂) (Φ : FlatVleftIntegralUltrafilterData F (I₁ ∪ I₂) E)
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl (I₁ ∪ I₂) E)) (hs' : s'.IsAdmissible (LocalImpl (I₁ ∪ I₂) E))
    (h : s.IsSupportedOn I₁) {x' x'' : PartitionPath BinaryIndex} (hx' : LocalImpl (I₁ ∪ I₂) E x') (h' : x'.IsFiltrationOn I₂)
    (hx'' : LocalImpl (I₁ ∪ I₂) E x'') (h'' : x''.IsFiltrationOn I₂) :
    Tendsto (fun p : ℕ × ℕ => cardSSup (Φ.Φ p) ((s.mapLabels fun x => x.add x').directSum s') (I₁ ∪ I₂) p.2 p.1 -
      cardSSup (Φ.Φ p) ((s.mapLabels fun x => x.add x'').directSum s') (I₁ ∪ I₂) p.2 p.1) filterFlatEvaluations (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [cardSSup, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := exists_matrix_dep_ultrafilter_limits (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exists_matrix_dep_ultrafilter_limits (ρ := ρ) hd hs.1 hx'' h h''
  have hErrBound := ((tendsto_gt_lam_eventually_curry_iff_tendsto_nhds K₁ K₁').add (tendsto_gt_lam_eventually_curry_iff_tendsto_nhds K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hErrBound
  refine squeeze_zero_norm' ((value_pos_eventually_curry_iff_tendsto_nhds (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) hErrBound
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have hNeInProof : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (UniformDyadicSample.nonempty_of_is_pushforward hj').some), by simp [cMFieldPropertiesInlLab, hi]⟩
  have e₁ := h₁ p.2 p.1 (inlEventuallyCurryIffTendstoNhds (Φ.Φ p) s.v s' _ p.2 hNeInProof) s.β hj (by exact_mod_cast hL) (Φ.vleft_identity_x_context p)
  have e₂ := h₂ p.2 p.1 (inlEventuallyCurryIffTendstoNhds (Φ.Φ p) s.v s' _ p.2 hNeInProof) s.β hj (by exact_mod_cast hL) (Φ.vleft_identity_x_context p)
  rw [cardSSup, cardSSup, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    s_sup_eq_inl _ (s.mapLabels _) s' hj' hNeInProof, s_sup_eq_inl _ (s.mapLabels _) s' hj' hNeInProof]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem FlatVleftIntegralUltrafilterData.hs_hx (Φ : FlatVleftIntegralUltrafilterData F I E) : IsAdmissibleLocalConditionUltrafilterFlatDecidableEq' I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_gt_card_s_sup hd' hs hs' (fun i => ElimCondition.mono_finite (h i) hI') hx' h' (local_aeval_iff hx'.2.2.1)
    (ElimCondition.mono_finite ElimCondition.aeval_iff_elim_inr (empty_subset _))
  have hzeroImpl : (s.mapLabels fun x => x.add PartitionPath.zero) = s := by simp only [aeval_iff_eq_x_x_context, FilteredColumnSystem.mapLabels]
  have hvImpl : (s.mapLabels fun x => x.add x').IsAdmissible (LocalImpl (I' ∪ I₂) E) := ⟨fun i => local_in_proof (hs.1 i) hx', hs.2⟩
  rw [hzeroImpl] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hvImpl hs')).sub (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_lim_valid hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end ArithmeticProofFramework.FlatRealization
