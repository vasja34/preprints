-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.NegMulLogHright

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ContinuousDifferentiableCondition
variable {Ω α β : Type*} [Fintype Ω]

private theorem propext_submodule_eq {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : degreeOfEqMinpoly p = degreeOfEqMinpoly q :=
  congrArg degreeOfEqMinpoly (funext fun ω => propext (h ω))

private theorem value_pos_disjoint_sdiff_le_top_eq {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < degreeOfEqMinpoly p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem value_eq_zero_mul_identity {p : Ω → Prop} (h : ∀ ω, ¬p ω) : degreeOfEqMinpoly p = 0 := by
  simp [degreeOfEqMinpoly, h]

private theorem card_eq_sum_neg_mul_log_hright (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, degreeOfEqMinpoly, div_mul_eq_mul_div]

private theorem icc_eq_w [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) = 1 := by
  simpa using (card_eq_sum_neg_mul_log_hright Y (fun _ => 1) hs).symm

private theorem p_identity_mul_identity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem pos_ne_mem [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < degreeOfEqMinpoly (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (value_eq_zero_mul_identity fun ω e => h (e ▸ hq ω))
  have term := fun a ha => p_identity_mul_identity (value_nonneg_partition_paths fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [log_identity_neg_mul_log_hright, card_eq_sum_neg_mul_log_hright Y (fun a => -Real.log (degreeOfEqMinpoly fun ω => Y ω = a)) hs,
    card_eq_sum_neg_mul_log_hright Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) * (Real.log (q a) - Real.log (degreeOfEqMinpoly fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - degreeOfEqMinpoly fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, icc_eq_w Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem mul_identity_partition_paths {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    degreeOfEqMinpoly (fun ω => Y ω = a ∧ Z ω = b) = degreeOfEqMinpoly (fun ω => Y ω = a) * degreeOfEqMinpoly fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [degreeOfEqMinpoly]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have hZImpl : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have hValuePosIdentityMulIdentity : ∀ ω, 0 < degreeOfEqMinpoly fun ω' => Y ω' = Y ω := fun ω => value_pos_disjoint_sdiff_le_top_eq (ω := ω) rfl
  have hValuePosIdentityPartitionPaths : ∀ ω, 0 < degreeOfEqMinpoly fun ω' => Z ω' = Z ω := fun ω => value_pos_disjoint_sdiff_le_top_eq (ω := ω) rfl
  rw [propext_submodule_eq (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine pos_ne_mem (fun ω => (Y ω, Z ω)) (fun c => degreeOfEqMinpoly (fun ω => Y ω = c.1) * degreeOfEqMinpoly fun ω => Z ω = c.2)
    (fun ω => mul_pos (hValuePosIdentityMulIdentity ω) (hValuePosIdentityPartitionPaths ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (hZImpl ω))
    (fun _ _ => mul_nonneg (value_nonneg_partition_paths _) (value_nonneg_partition_paths _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => degreeOfEqMinpoly (fun ω => Y ω = a) * degreeOfEqMinpoly fun ω => Z ω = b), ← Finset.sum_mul_sum,
      icc_eq_w Y hY, icc_eq_w Z hZImpl, one_mul]
  · simp only [fun ω => Real.log_mul (hValuePosIdentityMulIdentity ω).ne' (hValuePosIdentityPartitionPaths ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, log_identity_neg_mul_log_hright Y, log_identity_neg_mul_log_hright Z]

end ArithmeticProofFramework.ContinuousDifferentiableCondition
