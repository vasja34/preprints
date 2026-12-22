-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.SideData

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type} {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

def sideData (G : IccMaxData P) (A B C D : P) (x y : ℝ) : P := G.a_mem_intermediate_field (G.a_mem_intermediate_field A B x) (G.a_mem_intermediate_field D C x) y

theorem l_bound_liouville_flats (toAffinePoint : G.d B C ≤ L) (uniformPointsSucc : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field A B x) (G.a_mem_intermediate_field D C x) ≤ L := by
  have h := G.add_bound_dist_nonneg A B D C hx
  rw [G.or_comm_eq A D] at h
  nlinarith [hx.1, hx.2]

theorem add_bound_cond_succ_condition (differentiableOnIdentity : G.d A B ≤ L) (toAffinePoint : G.d B C ≤ L) (cd : G.d C D ≤ L) (uniformPointsSucc : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) (sideData G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.add_bound_comap_submodule _ (sideData G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.add_bound_dist_nonneg (G.a_mem_intermediate_field A B x) (G.a_mem_intermediate_field D C x) (G.a_mem_intermediate_field A B x') (G.a_mem_intermediate_field D C x') hy
    rw [G.mul_identity_dist_nonneg A B hx hx', G.mul_identity_dist_nonneg D C hx hx', G.or_comm_eq D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnIdentity (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold sideData
    linarith
  · rw [sideData, sideData, G.mul_identity_dist_nonneg _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (l_bound_liouville_flats toAffinePoint uniformPointsSucc hx') (abs_nonneg _)

theorem pow_bound_in_proof_cond_succ_condition_liouville_flats' {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (hvImpl : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.a_mem_intermediate_field u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hcnImpl := G.dist_bound_power_estimates hr (G.hIccEqMul u v r hr).1 (G.hIccEqMul u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hvImpl hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure CondSuccCondition (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace SideData

theorem l_identity_cond_succ_condition (h : SideData G.toTensorValuation L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field A B x) (G.a_mem_intermediate_field D C x) = L := by
  have supportEqUpdate : G.d D C = L := G.or_comm_eq C D ▸ h.cd
  refine le_antisymm (l_bound_liouville_flats h.toAffinePoint.le h.uniformPointsSucc.le hx) (h.l_bound_side_data hx.2 ?_ ?_ ?_ ?_)
  exacts [h.differentiableOnIdentity ▸ (G.hIccEqMul A B x hx).1, h.differentiableOnIdentity ▸ (G.hIccEqMul A B x hx).2, supportEqUpdate ▸ (G.hIccEqMul D C x hx).1,
    supportEqUpdate ▸ (G.hIccEqMul D C x hx).2]

theorem pow_bound_in_proof_ring (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := pow_bound_in_proof_cond_succ_condition_liouville_flats' h.value_nonneg_labelled_tensor h.differentiableOnIdentity.ge hx hp.a hp.b
  have h₂ := pow_bound_in_proof_cond_succ_condition_liouville_flats' h.value_nonneg_labelled_tensor (G.or_comm_eq C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact pow_bound_in_proof_cond_succ_condition_liouville_flats' h.value_nonneg_labelled_tensor (h.l_identity_cond_succ_condition hx).ge hy h₁ h₂

theorem side_data_ring (h : SideData F L A B C D) : CondSuccCondition F L A B C D A 0 0 :=
  ⟨by simp [F.value_eq_zero_algebra_map_identity], by simp [F.or_comm_eq B A, h.differentiableOnIdentity], by rw [F.or_comm_eq, h.ac]; linarith, by simp [h.uniformPointsSucc]⟩

theorem side_data_liouville_flats (h : SideData F L A B C D) : CondSuccCondition F L A B C D B 1 0 :=
  ⟨by simp [h.differentiableOnIdentity], by simp [F.value_eq_zero_algebra_map_identity], by simp [F.or_comm_eq C B, h.toAffinePoint], by rw [F.or_comm_eq, h.valuationLePow]; linarith⟩

theorem side_data_cond_succ_condition (h : SideData F L A B C D) : CondSuccCondition F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.toAffinePoint], by simp [F.value_eq_zero_algebra_map_identity], by simp [F.or_comm_eq D C, h.cd]⟩

theorem side_data_side_data (h : SideData F L A B C D) : CondSuccCondition F L A B C D D 0 1 :=
  ⟨by simp [F.or_comm_eq A D, h.uniformPointsSucc], by rw [h.valuationLePow]; linarith, by simp [h.cd], by simp [F.value_eq_zero_algebra_map_identity]⟩

theorem pow_bound_trans_eq (h : SideData G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    CondSuccCondition G.toTensorValuation L A B C D (sideData G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.or_comm_eq]
  · exact (h.pow_bound_in_proof_ring h.side_data_ring hx hy).trans_eq (by ring)
  · exact (h.pow_bound_in_proof_ring h.side_data_liouville_flats hx hy).trans_eq (by ring)
  · exact (h.pow_bound_in_proof_ring h.side_data_cond_succ_condition hx hy).trans_eq (by ring)
  · exact (h.pow_bound_in_proof_ring h.side_data_side_data hx hy).trans_eq (by ring)

theorem l_bound_cond_succ_condition (h : SideData G.toTensorValuation L A B C D) :
    L ≤ G.d (sideData G A B C D 0 (1 / 2)) (sideData G A B C D 1 (1 / 2)) := by
  have hL := h.value_nonneg_labelled_tensor
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.pow_bound_trans_eq (left_mem_Icc.2 zero_le_one) hm
  have hr := h.pow_bound_trans_eq (right_mem_Icc.2 zero_le_one) hm
  have mulMemOfReal : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu hvImpl => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hvImpl (by positivity)
    have h₃ := G.add_bound_comap_submodule u m v
    rw [G.or_comm_eq v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := mulMemOfReal h.uniformPointsSucc (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := mulMemOfReal (G.or_comm_eq B C ▸ h.toAffinePoint) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.to_affine_point_left_mem_icc_dist_comm.to_affine_point_left_mem_icc_dist_comm.to_affine_point_left_mem_icc_dist_comm.l_bound_side_data (by norm_num) l₁ l₂ r₁ r₂

theorem pow_bound_in_proof_cond_succ_condition (h : SideData G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.or_comm_eq, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := add_bound_cond_succ_condition h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := add_bound_cond_succ_condition h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.add_bound_comap_submodule (sideData G A B C D 0 (1 / 2)) (sideData G A B C D x (1 / 2)) (sideData G A B C D 1 (1 / 2))
  have t₂ := G.add_bound_comap_submodule (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) (sideData G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.value_nonneg_labelled_tensor (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) by linarith [h.l_bound_cond_succ_condition]) 2
  linarith

theorem pow_bound_in_proof_cond_succ_condition_liouville_flats (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (sideData G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (sideData G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (sideData G A B C D x s) (sideData G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [sideData, sideData, G.mul_identity_dist_nonneg _ _ hs ht, h.l_identity_cond_succ_condition hx]
  rcases h.value_nonneg_labelled_tensor.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hidImpl⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := pow_bound_in_proof_side_data G.toTensorValuation (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have keyImpl : (s + 1 / 2) * G.d (sideData G A B C D x (1 / 2)) p ^ 2 ≤ G.d (sideData G A B C D x y) p ^ 2 / 2 +
      s * G.d (sideData G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.pow_bound_in_proof_ring hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) hidImpl
  beta_reduce at h₆
  linarith

theorem pow_bound_in_proof_trans (h : SideData G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (sideData G A B C D x y) (sideData G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.pow_bound_in_proof_cond_succ_condition_liouville_flats (h.pow_bound_trans_eq hx' hy') hx hy ?_
  have := h.pow_bound_in_proof_cond_succ_condition_liouville_flats (h.pow_bound_trans_eq hx hm) hx' hy' (by simpa using h.pow_bound_in_proof_cond_succ_condition hx' hx)
  rw [G.or_comm_eq]
  linarith

theorem pow_identity_cond_succ_condition (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.pow_bound_in_proof_ring hp hx hy) ((h.pow_bound_in_proof_trans hx hy hξ hη).trans (pow_le_pow_left₀ (G.value_nonneg_comap_submodule _ _) ?_ 2))
  have h0 : G.d (sideData G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.pow_bound_in_proof_ring hp hξ hη) (sq_nonneg _))
  have := G.add_bound_comap_submodule (sideData G A B C D x y) p (sideData G A B C D ξ η)
  rwa [G.or_comm_eq p, h0, add_zero] at this

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework
