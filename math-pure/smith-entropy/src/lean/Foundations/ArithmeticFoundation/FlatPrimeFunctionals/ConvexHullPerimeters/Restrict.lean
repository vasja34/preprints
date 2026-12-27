-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory

def CondSuccCondition (δ : ℝ) (K K' : Set EuclideanPlane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_in_proof_restrict {K : Set EuclideanPlane} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set EuclideanPlane, Convex ℝ K' ∧ CondSuccCondition δ K K' ∧ CondSuccCondition δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hqqImpl⟩ := h1 q hq
  obtain ⟨r, hr, hrrImpl⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem is_compact_gt_filter {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlane} (hL : IsCompact L) (subringInvolutiveTest : ι → Set EuclideanPlane)
    (h : ∀ i, (subringInvolutiveTest i).Nonempty ∧ IsCompact (subringInvolutiveTest i) ∧ Convex ℝ (subringInvolutiveTest i) ∧ subringInvolutiveTest i ⊆ L) :
    ∃ K : Set EuclideanPlane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), CondSuccCondition δ K (subringInvolutiveTest i) ∧ CondSuccCondition δ (subringInvolutiveTest i) K := by
  let C : ι → NonemptyCompacts EuclideanPlane := fun i => ⟨⟨subringInvolutiveTest i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have valuationAlgebraMapConvexHullLeSum : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), CondSuccCondition δ K (subringInvolutiveTest i) ∧ CondSuccCondition δ (subringInvolutiveTest i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set EuclideanPlane)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex_in_proof_restrict K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, valuationAlgebraMapConvexHullLeSum⟩
  obtain ⟨i, hi⟩ := (valuationAlgebraMapConvexHullLeSum δ hδ).exists
  exact ⟨subringInvolutiveTest i, (h i).2.2.1, hi⟩

def restrict_impl_restrict (c : EuclideanPlane) (τ : ℝ) (p : EuclideanPlane) : EuclideanPlane := (1 - τ) • p + τ • c

open Pointwise in
theorem restrict_eq_mul {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (hNeInProof : K.Nonempty) (c : EuclideanPlane) {τ : ℝ} (hτ : τ ≤ 1) :
    sinInProof (restrict_impl_restrict c τ '' K) = (1 - τ) * sinInProof K := by
  have e : restrict_impl_restrict c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, add_identity_exists_flat (hK.smul₀ _) Bornology.isBounded_singleton hNeInProof.smul_set (Set.singleton_nonempty _),
    mul_identity_exists_flat hK (sub_nonneg.2 hτ), value_eq_zero_exists_flat, add_zero]

private theorem add_mem_convex_hull {K : Set EuclideanPlane} (hNeInProof : K.Nonempty) : ∃ (S : Set EuclideanPlane) (c : EuclideanPlane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hspanImpl, hind⟩ := exists_affineIndependent ℝ EuclideanPlane K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspanImpl, affineSpan_nonempty]
    exact hNeInProof
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hspanImpl]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem restrict_inclusion {K : Set EuclideanPlane} (hNeInProof : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧
      restrict_impl_restrict c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlane) := by
  obtain ⟨S₀, c, r, hHballRestrict, hCardIdentityRestrict, hc₀, hr, hball⟩ := add_mem_convex_hull hNeInProof
  refine ⟨c, convexHull_min hCardIdentityRestrict hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, extRestrict, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have hDistEqHcover : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(hHballRestrict.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := hDistEqHcover _ hNeInProof.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨hCardIdentityRestrict, extRestrict⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hDistEqHcover p hp
    rw [Set.Finite.coe_toFinset]
    have finsuppSingleRestrict : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (extRestrict hq) _ finsuppSingleRestrict)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [restrict_impl_restrict, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
