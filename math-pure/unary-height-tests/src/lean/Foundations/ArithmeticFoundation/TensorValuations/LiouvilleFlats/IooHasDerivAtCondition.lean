-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.CosEqK

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.ComputableIrreducibleCondition

variable {P : Type} (G : IccMaxData P)

def IooHasDerivAtConditionLiouvilleFlats : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.a_mem_intermediate_field a b r) →
    HasDerivAt (fun s => G.d q (G.a_mem_intermediate_field a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem IooHasDerivAtConditionLiouvilleFlats.max_bound_ioo_has_deriv_at_condition (h : IooHasDerivAtConditionLiouvilleFlats G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.a_mem_intermediate_field a b s)) r) :
    G.d q (G.a_mem_intermediate_field a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.value_nonneg_comap_submodule q (G.a_mem_intermediate_field a b r)).eq_or_lt with h0 | h0
  · have h1 := G.add_bound_comap_submodule a q (G.a_mem_intermediate_field a b r)
    rw [(G.hIccEqMul a b r (Set.Ioo_subset_Icc_self hr)).1, G.or_comm_eq a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := value_ne_zero_integral_le_real G hab hd
  have ht := mv_polynomial_bound_cos_eq_k (G.convex_on_gt_dist_nonneg a b q) hr hk
  simp only [left_mem_icc_zero_le_one_eq, right_mem_icc_zero_le_one_eq] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem IooHasDerivAtConditionLiouvilleFlats.card_gt_ioo_has_deriv_at_condition (h : IooHasDerivAtConditionLiouvilleFlats G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.a_mem_intermediate_field a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.value_nonneg_comap_submodule a b).eq_or_lt with hab | hab
  · have h1 := G.add_bound_comap_submodule q a (G.a_mem_intermediate_field a b s)
    rw [(G.hIccEqMul a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hAddLeOne⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiable_at_gt a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have hIooIdentityIooHasDerivAtCondition : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.add_bound_comap_submodule q (G.a_mem_intermediate_field a b r) (G.a_mem_intermediate_field a b s)
  rw [G.mul_identity_dist_nonneg a b (Set.Ioo_subset_Icc_self hIooIdentityIooHasDerivAtCondition) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.max_bound_ioo_has_deriv_at_condition a b q hIooIdentityIooHasDerivAtCondition hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem IooHasDerivAtConditionLiouvilleFlats.dist_bound_tensor_valuation (h : IooHasDerivAtConditionLiouvilleFlats G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.add_bound_comap_submodule p a b
  have hbpImpl := G.add_bound_comap_submodule p b a
  rw [G.or_comm_eq b a] at hbpImpl
  obtain ⟨s, hs, hLocEqPos⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.value_nonneg_comap_submodule a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.card_gt_ioo_has_deriv_at_condition a b p hs
  rw [← hLocEqPos, max_self] at hp
  have hpq := G.add_bound_comap_submodule p (G.a_mem_intermediate_field a b s) q
  rw [G.or_comm_eq (G.a_mem_intermediate_field a b s) q] at hpq
  rw [G.or_comm_eq a p, G.or_comm_eq b q, G.or_comm_eq a q]
  rcases le_max_iff.1 (h.card_gt_ioo_has_deriv_at_condition a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem not_forall_not_le (h : ¬IooHasDerivAtConditionLiouvilleFlats G) {O : MemConstMaxMaxData} (hG : G.DistLeAdd O) : FlatConditionFlatAndLiouvilleCertificate O := by
  simp only [IooHasDerivAtConditionLiouvilleFlats, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := cos_eq_k hk
  obtain ⟨F, -, hF, -⟩ := G.dist_nonneg_dist_nonneg a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end ArithmeticProofFramework.ComputableIrreducibleCondition
