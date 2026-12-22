-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatIntegralEstimates.TelescopingBounds.FoundationsLemmas
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Range
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (vleft)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem vleft_eq_range (y : V → EuclideanPlane) : vleft y = sinInProof (Set.range y) := by
  simp only [vleft, sinInProof, SinCosTheory.range_eq_cos]

theorem range_eq_vleft (y : V → EuclideanPlane) : rangeEuclideanPlane y + rangeConvexHullPerimeters y = vleft y := by
  have hc := SinCosTheory.continuous_range y
  rw [vleft_eq_range, rangeEuclideanPlane, rangeConvexHullPerimeters, sinInProof, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuous_in_proof_range_eq_max (hK : Bornology.IsBounded K) : Continuous (value_eq_zero_range K) := SinCosTheory.continuous_in_proof_range_eq_max hK

theorem value_eq_zero_exists_flat (p : EuclideanPlane) : sinInProof {p} = 0 := by
  simp only [sinInProof, SinCosTheory.cos_sin_identity_euclidean_plane, SinCosTheory.cos_sin_eq_zero_sub_bound, zero_div]

private theorem sin_eq_zero : sinInProof ∅ = 0 := by simp [sinInProof, SinCosTheory.empty_identity_range_eq_max]

private theorem add_bound_hk_le (h : K ⊆ K') (hNeInProof : K.Nonempty) (hK' : Bornology.IsBounded K') :
    sinInProof K ≤ sinInProof K' := by
  simpa using SinCosTheory.add_bound_sub_bound (hK'.subset h) hK' 0 0 fun θ => by
    simpa [SinCosTheory.cos_sin_eq_zero] using SinCosTheory.c_bound_hk_le h hNeInProof hK' θ

theorem value_nonneg_exists_flat (hK : Bornology.IsBounded K) : 0 ≤ sinInProof K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact sin_eq_zero.ge
  · exact value_eq_zero_exists_flat p ▸ add_bound_hk_le (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem eq_empty_or_nonempty_value_nonneg_le (h : K ⊆ K') (hK' : Bornology.IsBounded K') : sinInProof K ≤ sinInProof K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact sin_eq_zero ▸ value_nonneg_exists_flat hK'
  · exact add_bound_hk_le h hNeInProof hK'

theorem convex_hull_identity (hK : Bornology.IsBounded K) : sinInProof (convexHull ℝ K) = sinInProof K := by
  rw [sinInProof, sinInProof, SinCosTheory.convex_hull_identity_range_eq_max hK]

private theorem range_eq_dist (p q : EuclideanPlane) : sinInProof (Set.range ![p, q]) = dist p q := by
  simp only [sinInProof, SinCosTheory.range_eq_max, SinCosTheory.max_eq_dist]
  ring

theorem dist_bound_exists_flat (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ sinInProof K := by
  rw [← range_eq_dist]
  refine eq_empty_or_nonempty_value_nonneg_le ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem add_identity_exists_flat (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    sinInProof (K + K') = sinInProof K + sinInProof K' := by
  simp only [sinInProof, SinCosTheory.has_finite_support_gt hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_in_proof_range_eq_max hK).intervalIntegrable _ _)
    ((continuous_in_proof_range_eq_max hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem mul_identity_exists_flat (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : sinInProof (t • K) = t * sinInProof K := by
  have _ := hK
  simp only [sinInProof, SinCosTheory.mul_identity_range_eq_max K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem add_bound_exists_flat (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    sinInProof K ≤ sinInProof K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact sin_eq_zero ▸ add_nonneg (value_nonneg_exists_flat hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine SinCosTheory.add_bound_sub_bound hK hK' 0 δ fun θ => SinCosTheory.c_bound_range_eq_max hNeInProof fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [SinCosTheory.cos_sin_eq_zero]
  linarith [SinCosTheory.cos_sin_bound_convex_hull_perimeters θ p q, SinCosTheory.cos_sin_bound hK' hq θ]

theorem sub_bound_exists_flat (hK : Bornology.IsBounded K) (hNeInProof : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ sinInProof K - ε ≤ sinInProof S := by
  have htbImpl : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htbImpl _ hδ
  have valuationAlgebraMapConvexHullLeSum : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset EuclideanPlane using hfin
  obtain ⟨p, hp⟩ := hNeInProof
  obtain ⟨q, hq, -⟩ := valuationAlgebraMapConvexHullLeSum p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := add_bound_exists_flat S.finite_toSet.isBounded hδ.le valuationAlgebraMapConvexHullLeSum
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem vleft_nonneg (y : V → EuclideanPlane) : 0 ≤ vleft y := vleft_eq_range y ▸ value_nonneg_exists_flat (SinCosTheory.is_bounded_range y)

theorem vleft_bound (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    vleft y ≤ vleft y' := by
  rw [vleft_eq_range, vleft_eq_range, ← convex_hull_identity (SinCosTheory.is_bounded_range y')]
  exact eq_empty_or_nonempty_value_nonneg_le (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (SinCosTheory.is_bounded_range y'))

theorem vleft_identity_exists_flat (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') : vleft y = vleft y' := by
  rw [vleft_eq_range, vleft_eq_range, h]

theorem vleft_identity_euclidean_plane (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : vleft (fun v => t • y v) = t * vleft y := by
  rw [vleft_eq_range, vleft_eq_range, ← mul_identity_exists_flat (SinCosTheory.is_bounded_range y) ht, Set.smul_set_range]

theorem vleft_identity_convex_hull_perimeters (y : V → EuclideanPlane) (c : EuclideanPlane) : vleft (fun v => y v + c) = vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact vleft_identity_exists_flat _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [vleft_eq_range, sinInProof, SinCosTheory.range_identity_range_eq_max]
  rw [intervalIntegral.integral_add ((SinCosTheory.continuous_range y).intervalIntegrable _ _)
    ((SinCosTheory.continuous_gt_cos_sin c).intervalIntegrable _ _), SinCosTheory.cos_sin_eq_zero_sub_bound, add_zero]

theorem vleft_eq_zero (p : EuclideanPlane) : vleft (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (vleft_nonneg _)
  rw [vleft_eq_range, ← value_eq_zero_exists_flat p]
  exact eq_empty_or_nonempty_value_nonneg_le Set.range_const_subset Bornology.isBounded_singleton

theorem vleft_bound_exists_flat (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    vleft y ≤ vleft y' + Real.pi * δ := by
  rw [vleft_eq_range, vleft_eq_range]
  refine add_bound_exists_flat (SinCosTheory.is_bounded_range y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem vleft_eq_dist (p q : EuclideanPlane) : vleft ![p, q] = dist p q := by rw [vleft_eq_range, range_eq_dist]

theorem vleft_eq_dist_exists_flat (p q r : EuclideanPlane) : vleft ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : EuclideanPlane, IntervalIntegrable (fun θ => |cosSin θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (SinCosTheory.continuous_gt_cos_sin d).abs.intervalIntegrable _ _
  have h := SinCosTheory.mul_eq_integral (SinCosTheory.is_bounded_range ![p, q, r])
  simp only [SinCosTheory.range_eq_cos_sin] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), SinCosTheory.cos_sin_eq_norm, SinCosTheory.cos_sin_eq_norm,
    SinCosTheory.cos_sin_eq_norm] at h
  rw [vleft_eq_range, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_identity_separation_quotient_metric_space (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, SinCosTheory.norm_eq_pow]
  congr 1
  simp; ring

theorem vleft_eq_pow {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    vleft ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := SinCosTheory.mul_eq_integral_sub_bound (SinCosTheory.is_bounded_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [SinCosTheory.integral_identity_sub_bound (by linarith) fun θ hθ => SinCosTheory.range_eq_max_sin_cos_theory (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    SinCosTheory.integral_identity_sub_bound (by linarith) fun θ hθ => SinCosTheory.range_eq_max_range_le_mul (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    SinCosTheory.max_eq_sin, SinCosTheory.max_eq_sin, dist_identity_separation_quotient_metric_space, dist_identity_separation_quotient_metric_space, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [vleft_eq_range]
  linarith

theorem pow_bound_in_proof_exists_flat {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have hdivImpl : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have hrestImpl : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have cardBaseChange : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, cardBaseChange]
  constructor <;> linarith

theorem range_bound_exists_flat (k : V → EuclideanPlane) (i : V) : k i 1 ≤ rangeEuclideanPlane k := by
  have h := SinCosTheory.integral_bound_sub_bound Real.pi_pos.le (SinCosTheory.continuous_gt_cos_sin (k i)) (SinCosTheory.continuous_range k)
    fun θ _ => SinCosTheory.cos_sin_le_range k i θ
  rw [SinCosTheory.cos_sin_eq_mul] at h
  unfold rangeEuclideanPlane
  linarith

theorem range_bound_euclidean_plane (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ rangeConvexHullPerimeters k := by
  have h := SinCosTheory.integral_bound_sub_bound (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (SinCosTheory.continuous_gt_cos_sin (k i)) (SinCosTheory.continuous_range k) fun θ _ => SinCosTheory.cos_sin_le_range k i θ
  rw [SinCosTheory.cos_sin_eq_mul_sub_bound] at h
  unfold rangeConvexHullPerimeters
  linarith

theorem range_identity_exists_flat [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) : rangeEuclideanPlane (fun v => k v + c) = rangeEuclideanPlane k + c 1 := by
  simp only [rangeEuclideanPlane, SinCosTheory.range_identity_range_eq_max]
  rw [intervalIntegral.integral_add ((SinCosTheory.continuous_range k).intervalIntegrable _ _)
    ((SinCosTheory.continuous_gt_cos_sin c).intervalIntegrable _ _), SinCosTheory.cos_sin_eq_mul]
  ring

theorem vleft_eq_range_exists_flat (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    vleft (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeEuclideanPlane k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have haaImpl : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have hupImpl : rangeEuclideanPlane (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeEuclideanPlane k := by
    rw [rangeEuclideanPlane, rangeEuclideanPlane, SinCosTheory.integral_identity_sub_bound hπ.le fun θ hθ => SinCosTheory.range_identity_euclidean_plane k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have hlowImpl : rangeConvexHullPerimeters (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have sinExistsFlat : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [rangeConvexHullPerimeters, two_mul Real.pi, SinCosTheory.integral_identity_sub_bound (by linarith) fun θ hθ => SinCosTheory.range_eq_max_convex_hull_perimeters k h (sinExistsFlat θ hθ),
      SinCosTheory.max_eq_sin, dist_identity_separation_quotient_metric_space, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 haaImpl)]
    simp; ring
  rw [← range_eq_vleft, hupImpl, hlowImpl, add_assoc]

theorem vleft_bound_convex_hull_perimeters (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    vleft (fun o : Option V => o.elim !₂[0, H] base) + rangeEuclideanPlane k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      vleft (Sum.elim base fun i => !₂[0, H] + k i) := by
  have hNeInProof : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := SinCosTheory.range_bound_range_le_mul base k !₂[0, H] h0
  set A : Option V → EuclideanPlane := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → EuclideanPlane := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => value_eq_zero_range (Set.range B) θ - value_eq_zero_range (Set.range A) θ - value_eq_zero_range (Set.range k) θ with hf
  have hCNotMemAdjoin := SinCosTheory.continuous_range A
  have hCBoundInfMemTerm := SinCosTheory.continuous_range B
  have hTotalDegreeLePow := SinCosTheory.continuous_range k
  have hcf : Continuous f := (hCBoundInfMemTerm.fun_sub hCNotMemAdjoin).fun_sub hTotalDegreeLePow
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have hConstantCoeffEqZero : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have finsuppSingleExistsFlat : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have hCoeffEqU : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have hContDiffAtIdentityExistsFlat : ψ ≤ Real.pi / 2 := min_le_right _ _
  have hMulIdentityExistsFlat := SinCosTheory.mul_le_integral (c := -(δ * (Y / H))) hConstantCoeffEqZero hcf fun θ hθ => by
    linarith [hmono θ, SinCosTheory.range_le_mul_convex_hull_perimeters hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have existsBallExistsFlat := SinCosTheory.mul_le_integral (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [SinCosTheory.range_bound_convex_hull_perimeters base k !₂[0, H] fun v => SinCosTheory.cos_sin_bound_range_le_mul hH hϖ hY (hb v) hθ.1 hθ.2]
  have hSubIdentityExistsFlat := SinCosTheory.mul_le_integral (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, SinCosTheory.range_bound_nonempty (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (rangeEuclideanPlane B - rangeEuclideanPlane A - rangeEuclideanPlane k) := by
    rw [intervalIntegral.integral_sub ((hCBoundInfMemTerm.fun_sub hCNotMemAdjoin).intervalIntegrable _ _) (hTotalDegreeLePow.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hCBoundInfMemTerm.intervalIntegrable _ _) (hCNotMemAdjoin.intervalIntegrable _ _), rangeEuclideanPlane, rangeEuclideanPlane, rangeEuclideanPlane]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have hlowImpl : rangeConvexHullPerimeters A ≤ rangeConvexHullPerimeters B :=
    div_le_div_of_nonneg_right (SinCosTheory.integral_bound_sub_bound (by linarith) hCNotMemAdjoin hCBoundInfMemTerm fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (hConstantCoeffEqZero.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right hCoeffEqU hδ
  have e3Impl : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg hConstantCoeffEqZero (mul_nonneg hδ (hConstantCoeffEqZero.trans hφ1))
  have e4 : 0 ≤ ψ * δ := mul_nonneg finsuppSingleExistsFlat hδ
  rw [← range_eq_vleft, ← range_eq_vleft]
  linarith

theorem vleft_identity_hv_impl (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hvImpl : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    vleft (fun o : Option V => o.elim b y) - vleft y = vleft ![0, !₂[0, H], b] - H := by
  have edgeRangeLeMul : vleft ![0, !₂[0, H]] = H := by
    rw [vleft_eq_dist, dist_zero_left, SinCosTheory.norm_eq_pow]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := SinCosTheory.range_identity_range_le_mul y hu hvImpl hy b hb
  conv_rhs => enter [2]; rw [← edgeRangeLeMul]
  simp only [vleft_eq_range]
  exact le_antisymm
    (SinCosTheory.sub_bound_convex_hull_perimeters (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _)
      (SinCosTheory.is_bounded_range _) fun θ => (h θ).le)
    (SinCosTheory.sub_bound_convex_hull_perimeters (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _)
      (SinCosTheory.is_bounded_range _) fun θ => (h θ).ge)

theorem exists_flat_convex_hull_perimeters (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ G : Flat, G.IsPositivelyHomogeneous ∧
    ∀ x : LabelledTensor EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_identity_separation_quotient_metric_space, dist_eq_norm, SinCosTheory.norm_eq_pow, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have hsmulImpl : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toTensorValuation.comapSubmodule σ, fun p q => by rw [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← hsmulImpl] at hx
  exact hx

end ArithmeticProofFramework.FlatRealization
