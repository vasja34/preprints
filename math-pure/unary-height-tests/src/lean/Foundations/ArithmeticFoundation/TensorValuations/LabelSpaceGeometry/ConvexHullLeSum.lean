-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.MulLeRange
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SinTwoPiPos

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace Flat
open FlatRealization FlatRealization.SinCosTheory ForAllDataTranscendentalCondition.StarCondition Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem vleft_eq_range_convex_hull_le_sum (y : V → EuclideanPlane) : vleft y = sinInProof (Set.range y) := by
  simp only [vleft, sinInProof, range_eq_cos]

private theorem range_identity_convex_hull_le_sum (y : V → EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range fun v => -y v) θ = value_eq_zero_range (Set.range y) (θ + π) := by
  have h : ∀ v, cosSin θ (-y v) = cosSin (θ + π) (y v) := fun v => by
    rw [cos_sin_identity_range_eq_max, ← zero_sub, cos_sin_identity, cos_sin_eq_zero, zero_sub]
  exact le_antisymm (range_le_c fun v => h v ▸ cos_sin_le_range y v _)
    (range_le_c fun v => h v ▸ cos_sin_le_range (fun v => -y v) v θ)

theorem vleft_identity_convex_hull_le_sum (y : V → EuclideanPlane) : vleft (fun v => -y v) = vleft y := by
  have h := mul_eq_integral_sub_bound (is_bounded_range y) π
  have hc := continuous_range y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [vleft_eq_range_convex_hull_le_sum, vleft_eq_range_convex_hull_le_sum, sinInProof]
  simp only [range_identity_convex_hull_le_sum]
  rw [intervalIntegral.integral_comp_add_right (value_eq_zero_range (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def maximalIdealIdentity (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem add_le_range_convex_hull_le_sum (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    cosSin θ (y v) + δ ≤ value_eq_zero_range (Set.range (maximalIdealIdentity y δ)) θ := by
  refine le_trans ?_ (cos_sin_le_range (maximalIdealIdentity y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have honeImpl : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [maximalIdealIdentity, cos_sin_identity_convex_hull_perimeters, cos_sin_eq_cos, habs, habs]
  linarith [mul_le_mul_of_nonneg_left honeImpl hδ]

private theorem range_bound_convex_hull_le_sum (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    sinInProof (Set.range (maximalIdealIdentity y δ)) ≤ sinInProof (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine add_bound_sub_bound (is_bounded_range _) (is_bounded_range y) 0 _ fun θ => range_le_c fun q => ?_
  rw [maximalIdealIdentity, cos_sin_identity_convex_hull_perimeters, cos_sin_eq_cos, cos_sin_eq_zero]
  linarith [cos_sin_le_range y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem range_le_vleft (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (vleft y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMapConvexHullLeSum⟩ := range_identity_sin_two_pi_pos (maximalIdealIdentity y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine p_mem_convex_hull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := valuationAlgebraMapConvexHullLeSum θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [add_le_range_convex_hull_le_sum y hδ.le v θ]⟩
  · have h1 := range_le_mul_mul_le_range (is_bounded_range _) hvar
    have h2 := range_bound_convex_hull_le_sum y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, vleft_eq_range_convex_hull_le_sum]
    linarith

private theorem range_eq_midpoint (y : V → EuclideanPlane) (θ : ℝ) : ∃ q : V × V,
    value_eq_zero_range (Set.range y) θ + value_eq_zero_range (Set.range y) (θ + π) = 2 * cosSin θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := at_top_identity y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, hvImpl⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).pos_eq_cos_sin, (hP (θ + π)).pos_eq_cos_sin, ← hu, ← hvImpl, cos_sin_identity_range_eq_max, midpoint_eq_smul_add, cos_sin_identity_hv_impl,
    ← sub_eq_add_neg (y u), cos_sin_identity, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem sum_bound_convex_hull_le_sum {n : ℕ} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) (θ : ℝ) :
    4 * cosSin θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |cosSin θ (e i)| := by
  have hsum : ∀ f : Fin n → EuclideanPlane, cosSin θ (∑ i, f i) = ∑ i, cosSin θ (f i) := fun f =>
    map_sum (⟨⟨cosSin θ, cos_sin_eq_zero θ⟩, cos_sin_identity_convex_hull_perimeters θ⟩ : EuclideanPlane →+ ℝ) f univ
  rw [neg_add_eq_sub, cos_sin_identity, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [cos_sin_identity_hv_impl, cos_sin_identity_hv_impl]
    linarith [le_abs_self (cosSin θ (e i))]
  · rw [cos_sin_identity_hv_impl, cos_sin_eq_zero]
    linarith [neg_le_abs (cosSin θ (e i))]

theorem convex_hull_le_sum (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ vleft y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMapConvexHullLeSum⟩ := range_identity_sin_two_pi_pos y (div_pos hε pi_pos)
  let e : ℕ → EuclideanPlane := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine p_mem_convex_hull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := range_eq_midpoint y θ
    have h1 := sum_bound_convex_hull_le_sum (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |cosSin θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [hvar θ]⟩
  · have hlen := mul_le_range_convex_hull_perimeters (is_bounded_range y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := valuationAlgebraMapConvexHullLeSum φ
      obtain ⟨j, hj, h2⟩ := valuationAlgebraMapConvexHullLeSum (φ + π)
      have h3 := mul_le_range (fun i => cosSin φ (p i)) (congrArg _ hclosed) hi hj
      rw [cos_sin_identity_range_eq_max] at h2
      simp only [e, cos_sin_identity]
      linarith [le_abs_self (cosSin φ (p i) - cosSin φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), vleft_eq_range_convex_hull_le_sum]
    linarith

end Flat

end ArithmeticProofFramework
