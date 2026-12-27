-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
variable {K K' : Set EuclideanPlane} {p : EuclideanPlane}

theorem periodic_exists_mem_ico_lt (h : K' ⊆ K) (hNeInProof : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : value_eq_zero_range K' θ < value_eq_zero_range K θ) : sinInProof K' < sinInProof K := by
  have hper : Function.Periodic (fun θ => value_eq_zero_range K θ - value_eq_zero_range K' θ) (2 * Real.pi) :=
    (SinCosTheory.periodic_in_proof K).sub (SinCosTheory.periodic_in_proof K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous_in_proof_range_eq_max (hK.subset h)).continuousOn (continuous_in_proof_range_eq_max hK).continuousOn
    (fun θ _ => SinCosTheory.c_bound_hk_le h hNeInProof hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold sinInProof
  linarith

def CosSinDistCondition (K : Set EuclideanPlane) (p : EuclideanPlane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * cosSin θ q + η * dist q p ^ 2 ≤ ρ * cosSin θ p

theorem CosSinDistCondition.metric_strict_bound_r_pos_mem_point_is_bounded_data (hp : CosSinDistCondition K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (hNeInProof : (K \ Metric.ball p r).Nonempty) : sinInProof (K \ Metric.ball p r) < sinInProof K := by
  obtain ⟨mulRingNorm, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have hfarImpl : ∀ q ∈ K \ Metric.ball p r, ρ * cosSin θ q + η * r ^ 2 ≤ ρ * cosSin θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have hMatrixBound : 0 < η * r ^ 2 := by positivity
  have hLamBoundDataAt : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := hNeInProof
    linarith [hfarImpl q hq]
  refine periodic_exists_mem_ico_lt Set.sdiff_subset hNeInProof hK (θ := θ) ?_
  have hle : value_eq_zero_range (K \ Metric.ball p r) θ ≤ cosSin θ p - η * r ^ 2 / ρ := SinCosTheory.c_bound_range_eq_max hNeInProof fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hLamBoundDataAt]
    linarith [hfarImpl q hq]
  linarith [SinCosTheory.cos_sin_bound hK mulRingNorm θ, div_pos hMatrixBound hLamBoundDataAt]

private theorem cos_sin_eq_add (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : EuclideanPlane, ρ * cosSin θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [cosSin]
  linear_combination q 0 * h1 + q 1 * h2

private theorem cos_sin_r_pos_mem_point_is_bounded_data (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, cosSin θ q + η * ‖q‖ ^ 2 ≤ cosSin θ p + η * ‖p‖ ^ 2) : CosSinDistCondition K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := cos_sin_eq_add (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [SinCosTheory.norm_eq_pow_range_eq_max, SinCosTheory.norm_eq_pow_range_eq_max, cosSin, cosSin] at hq'
  rw [hφ, hφ, dist_eq_norm, SinCosTheory.norm_eq_pow_range_eq_max, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem sub_bound_r_pos_mem_point_is_bounded_data (hK : IsCompact K) (hNeInProof : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset EuclideanPlane, P.Nonempty ∧ (∀ p ∈ P, CosSinDistCondition K p) ∧ sinInProof K - ε ≤ sinInProof P := by
  obtain ⟨R, hR0Impl, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have hValueNonneg : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, CosSinDistCondition K p ∧ value_eq_zero_range K θ ≤ cosSin θ p + δ := fun θ => by
    have hc : Continuous fun q : EuclideanPlane => cosSin θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (SinCosTheory.continuous_cos_sin θ).fun_add (by fun_prop)
    obtain ⟨p, hp, hIsMaximalEqIdeal⟩ := hK.exists_isMaxOn hNeInProof hc.continuousOn
    refine ⟨p, cos_sin_r_pos_mem_point_is_bounded_data hp hη hIsMaximalEqIdeal, SinCosTheory.c_bound_range_eq_max hNeInProof fun q hq => ?_⟩
    have h1 : cosSin θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ cosSin θ p + δ / R ^ 2 * ‖p‖ ^ 2 := hIsMaximalEqIdeal hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | CosSinDistCondition K p} := hK.isBounded.subset fun p hp => hp.1
  have hadmissible : sinInProof K ≤ sinInProof {p | CosSinDistCondition K p} + Real.pi * δ := SinCosTheory.add_bound_sub_bound hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [SinCosTheory.cos_sin_eq_zero]
    linarith [SinCosTheory.cos_sin_bound hE hp θ]
  obtain ⟨P, hPNeBot, hP, hSubBoundHalfPos⟩ := sub_bound_exists_flat hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at hadmissible
  exact ⟨P, hPNeBot, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure RPosMemPointIsBoundedData (K : B → Set EuclideanPlane) (ε : ℝ) (P : B → Finset EuclideanPlane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  hValuePosRPosMemPointIsBoundedData : 0 < γ₀
  mem : ∀ b, (P b : Set EuclideanPlane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ sinInProof (K b) - ε ≤ sinInProof (P b)
  matrixTaggedFunctionalRealization : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  completionIdentity : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ sinInProof (K b) - sinInProof (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem mul_le_d (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem exists_hadmissible_sub_bound (K : B → Set EuclideanPlane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, RPosMemPointIsBoundedData K ε P r γ₀ := by
  classical
  choose P₀ hNeInProof himageInProof hadmissible using fun b => sub_bound_r_pos_mem_point_is_bounded_data (hK b).2 (hK b).1 hε
  let P : B → Finset EuclideanPlane := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ CosSinDistCondition (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, himageInProof b p (by simpa [P, hb] using hp)⟩
  have hDistEqByRPosMemPointIsBoundedData : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => mul_le_d 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [mul_le_d 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, hr2Impl, hr3Impl⟩, hr⟩ := ((hDistEqByRPosMemPointIsBoundedData.and (hout.and
    (mul_le_d ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have hMatrixBound : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ sinInProof (K b) - sinInProof (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      mul_le_d 2 (sub_pos.2 ((hP b p hp).2.metric_strict_bound_r_pos_mem_point_is_bounded_data (hK b).2.isBounded hr (hr2Impl b p hp)))
  obtain ⟨γ₀, hγ, hValueNonnegRPosMemPointIsBoundedData⟩ := (hMatrixBound.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, hValueNonnegRPosMemPointIsBoundedData, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, hr2Impl, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨hNeInProof b, hadmissible b⟩

theorem RPosMemPointIsBoundedData.sub_le_metric {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane} (h : RPosMemPointIsBoundedData K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset EuclideanPlane) (hS : ∀ b, (S b : Set EuclideanPlane) ⊆ K b) (b : B) :
    ∃ V : Finset EuclideanPlane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set EuclideanPlane) ⊆ K b ∧ sinInProof (K b) - γ₀ ≤ sinInProof V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, hFractionalIdealDistinct, hN, hSubBoundIsBounded⟩ := sub_bound_exists_flat (hK b).2.isBounded (hK b).1 h.hValuePosRPosMemPointIsBoundedData
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, hFractionalIdealDistinct.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, hSubBoundIsBounded.trans (eq_empty_or_nonempty_value_nonneg_le (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
