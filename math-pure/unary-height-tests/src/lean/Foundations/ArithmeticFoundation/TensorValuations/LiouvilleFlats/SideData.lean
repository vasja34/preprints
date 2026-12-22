-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.DistNonneg

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type}

theorem pow_bound_in_proof_side_data (F : TensorValuation P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.value_nonneg_comap_submodule _ _
  have hq : 0 ≤ q := h₂ ▸ F.value_nonneg_comap_submodule _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.dist_bound_power_estimates (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure SideData (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  differentiableOnIdentity : F.d A B = L
  toAffinePoint : F.d B C = L
  cd : F.d C D = L
  uniformPointsSucc : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  valuationLePow : F.d B D ^ 2 = 2 * L ^ 2

theorem value_nonneg_dist_bound (F : TensorValuation P) {L : ℝ} {A B C D : P} (differentiableOnIdentity : F.d A B ≤ L) (toAffinePoint : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (uniformPointsSucc : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : SideData F L A B C D := by
  have hL : 0 ≤ L := (F.value_nonneg_comap_submodule _ _).trans differentiableOnIdentity
  have hq := F.dist_bound_mul_mem_of_real A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.value_nonneg_comap_submodule _ _) differentiableOnIdentity 2
  have h2 := pow_le_pow_left₀ (F.value_nonneg_comap_submodule _ _) toAffinePoint 2
  have h3 := pow_le_pow_left₀ (F.value_nonneg_comap_submodule _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.value_nonneg_comap_submodule _ _) uniformPointsSucc 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.value_nonneg_comap_submodule _ _) differentiableOnIdentity ?_, side (F.value_nonneg_comap_submodule _ _) toAffinePoint ?_, side (F.value_nonneg_comap_submodule _ _) cd ?_,
    side (F.value_nonneg_comap_submodule _ _) uniformPointsSucc ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace SideData
variable {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

theorem value_nonneg_labelled_tensor (h : SideData F L A B C D) : 0 ≤ L := h.differentiableOnIdentity ▸ F.value_nonneg_comap_submodule _ _

theorem to_affine_point_left_mem_icc_dist_comm (h : SideData F L A B C D) : SideData F L B C D A :=
  ⟨h.toAffinePoint, h.cd, h.uniformPointsSucc, h.differentiableOnIdentity, h.valuationLePow, F.or_comm_eq A C ▸ h.ac⟩

theorem aeval_identity_depth_conj (h : SideData F L A B C D) : SideData F L B A D C :=
  ⟨F.or_comm_eq A B ▸ h.differentiableOnIdentity, F.or_comm_eq D A ▸ h.uniformPointsSucc, F.or_comm_eq C D ▸ h.cd, F.or_comm_eq B C ▸ h.toAffinePoint, h.valuationLePow, h.ac⟩

theorem pow_bound_in_proof_side_data_liouville_flats (h : SideData G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤ G.d (G.a_mem_intermediate_field A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.hIccEqMul A C _ hr
  have hD := G.dist_bound_power_estimates hr h₁ h₂ D
  have ht := G.add_bound_comap_submodule B (G.a_mem_intermediate_field A C (1 / 2)) D
  rw [G.or_comm_eq A D, h.uniformPointsSucc, h.cd, h.ac] at hD
  rw [G.or_comm_eq B (G.a_mem_intermediate_field A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.value_nonneg_comap_submodule _ _) ht 2
  rw [h.valuationLePow] at this
  nlinarith [sq_nonneg (G.d (G.a_mem_intermediate_field A C (1 / 2)) B - G.d (G.a_mem_intermediate_field A C (1 / 2)) D)]

theorem mul_bound_in_proof_side_data (h : SideData G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.a_mem_intermediate_field A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.value_nonneg_labelled_tensor
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.value_nonneg_comap_submodule _ _
  have he : 0 < G.d A C := by
    refine (G.value_nonneg_comap_submodule _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.a_mem_intermediate_field A C t) (G.a_mem_intermediate_field A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.mul_identity_dist_nonneg A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := pow_bound_in_proof_side_data G.toTensorValuation e₁ (G.hIccEqMul A C _ hr).2 (by rw [(G.hIccEqMul A C t ht).2]; ring) B
  rw [G.or_comm_eq C B, h.toAffinePoint] at key
  have hm := mul_le_mul_of_nonneg_left h.pow_bound_in_proof_side_data_liouville_flats (show 0 ≤ 1 - t by linarith)
  have keyImpl : (1 - t) * G.d (G.a_mem_intermediate_field A C (1 / 2)) B ^ 2 ≤ G.d (G.a_mem_intermediate_field A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at keyImpl
  refine le_of_sq_le_sq ?_ (G.value_nonneg_comap_submodule _ _)
  nlinarith [sq_nonneg (t * L)]

theorem pow_bound_in_proof_to_tensor_valuation (h : SideData G.toTensorValuation L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.value_nonneg_labelled_tensor
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have hcnImpl := G.dist_bound_power_estimates ht (G.hIccEqMul A C t ht).1 (G.hIccEqMul A C t ht).2 u
    have htrImpl := G.add_bound_comap_submodule (G.a_mem_intermediate_field A C t) u B
    have hB := h.mul_bound_in_proof_side_data h0.le h1
    rw [h₁, h.ac, G.or_comm_eq C u] at hcnImpl
    have hu : (r - t) * L ≤ G.d (G.a_mem_intermediate_field A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.a_mem_intermediate_field A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem l_bound_side_data (h : SideData G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (lamSubmodule : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.aeval_identity_depth_conj.pow_bound_in_proof_to_tensor_valuation (u := z) (r := 1 - r) (by linarith) (G.or_comm_eq z B ▸ z₂)
    (by rw [G.or_comm_eq, z₁]; ring)
  have hu := h.to_affine_point_left_mem_icc_dist_comm.to_affine_point_left_mem_icc_dist_comm.pow_bound_in_proof_to_tensor_valuation (u := u) (r := 1 - r) (by linarith) (G.or_comm_eq u C ▸ lamSubmodule)
    (by rw [G.or_comm_eq, u₁]; ring)
  have hq := G.dist_bound_mul_mem_of_real A z u D
  rw [z₁, G.or_comm_eq u D, u₁, h.uniformPointsSucc, G.or_comm_eq A u] at hq
  refine le_of_sq_le_sq ?_ (G.value_nonneg_comap_submodule _ _)
  nlinarith

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework
