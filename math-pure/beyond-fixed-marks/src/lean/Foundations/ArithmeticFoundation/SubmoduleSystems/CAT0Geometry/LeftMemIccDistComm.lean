-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UniformDistanceCondition

@[expose] public section

open Filter Topology Set
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

def ValuationPrimes (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesicPoint x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem ValuationPrimes.symm {z x y : X} {t : ℝ} (h : ValuationPrimes z x y t) (ht : t ∈ Icc (0:ℝ) 1) : ValuationPrimes z y x (1 - t) := by
  rw [ValuationPrimes, ← sub_identity_uniform_distance_condition x y ht, h, dist_comm y x]
  ring

theorem ValuationPrimes.lam_in_proof_left_mem_icc_dist_comm {z x y : X} {τ t : ℝ} (h : ValuationPrimes z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    ValuationPrimes z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := add_identity_uniform_distance_condition x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [x_identity_uniform_distance_condition, mul_zero, zero_add] at e
  have hcnImpl := dist_sq_geodesic_point_le x (geodesicPoint x y t) z hr
  rw [e, h, dist_identity_priority_normed_add_comm_group x y ht] at hcnImpl
  exact le_antisymm (dist_sq_geodesic_point_le x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem ValuationPrimes.all {z x y : X} {τ t : ℝ} (h : ValuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ValuationPrimes z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.lam_in_proof_left_mem_icc_dist_comm hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).lam_in_proof_left_mem_icc_dist_comm (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem ValuationPrimes.valuation_primes_left_mem_icc_dist_comm {z x y : X} (h : ValuationPrimes z x y (1 / 2)) : ValuationPrimes y z x (1 / 2) := by
  have analyticAtEqEval : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_sq_geodesic_point_le z x y lattice_iff_den) ?_
  rw [ValuationPrimes] at h
  have hzu := dist_identity_priority_normed_add_comm_group z x lattice_iff_den
  have hxu := dist_identity_metric_space_mid_theory z x lattice_iff_den
  generalize geodesicPoint z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_sq_geodesic_point_le u y z analyticAtEqEval
  have hx := dist_sq_geodesic_point_le u y x analyticAtEqEval
  have hy := dist_identity_metric_space_mid_theory u y analyticAtEqEval
  generalize geodesicPoint u y (1 / 3) = q at hz hx hy
  have hq := dist_sq_geodesic_point_le x y q lattice_iff_den
  have htriImpl := dist_triangle z q (geodesicPoint x y (1 / 2))
  have hP : 0 ≤ dist z (geodesicPoint x y (1 / 2)) := dist_nonneg
  generalize geodesicPoint x y (1 / 2) = p at h hq htriImpl hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP htriImpl 2
  have infinitePlaceLeftMemIccDistComm : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem ioo_membership_left_mem_icc_dist_comm : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem ValuationPrimes.to_affine_point_left_mem_icc_dist_comm {z x y : X} {τ t : ℝ} (h : ValuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ValuationPrimes y z x t := (h.all hτ lattice_iff_den).valuation_primes_left_mem_icc_dist_comm.all ioo_membership_left_mem_icc_dist_comm ht

theorem dist_identity_geodesic_point {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : ValuationPrimes z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (geodesicPoint z x s) (geodesicPoint z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : ValuationPrimes y z x s := h.to_affine_point_left_mem_icc_dist_comm hτ hs
  have h₂ : ValuationPrimes y z x (1 / 2 * s) := h.to_affine_point_left_mem_icc_dist_comm hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := add_identity_uniform_distance_condition z x (left_mem_Icc.2 zero_le_one) hs lattice_iff_den
  rw [x_identity_uniform_distance_condition, mul_zero, zero_add] at e
  have h₃ : ValuationPrimes y z (geodesicPoint z x s) (1 / 2) := by
    rw [ValuationPrimes, e, h₂, h₁, dist_identity_priority_normed_add_comm_group z x hs]
    ring
  have h₄ := (h₃.to_affine_point_left_mem_icc_dist_comm ioo_membership_left_mem_icc_dist_comm (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [ValuationPrimes, ← sub_identity_uniform_distance_condition z y ht, dist_comm (geodesicPoint z x s) y, h₁, dist_comm (geodesicPoint z x s) z,
    dist_identity_priority_normed_add_comm_group z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
