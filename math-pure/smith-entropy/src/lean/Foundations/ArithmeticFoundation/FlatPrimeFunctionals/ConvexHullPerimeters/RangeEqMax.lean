-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Range

@[expose] public section

open Bornology Real
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

theorem cos_sin_identity_convex_hull_perimeters (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p + q) = cosSin θ p + cosSin θ q := by
  simp only [cosSin, PiLp.add_apply]; ring

theorem cos_sin_identity (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p - q) = cosSin θ p - cosSin θ q := by
  simp only [cosSin, PiLp.sub_apply]; ring

theorem cos_sin_identity_hv_impl (θ t : ℝ) (p : EuclideanPlane) : cosSin θ (t • p) = t * cosSin θ p := by
  simp only [cosSin, PiLp.smul_apply, smul_eq_mul]; ring

theorem cos_sin_eq_zero (θ : ℝ) : cosSin θ 0 = 0 := by simp [cosSin]

theorem cos_sin_eq_cos (θ a b : ℝ) : cosSin θ !₂[a, b] = a * cos θ + b * sin θ := by simp [cosSin]

theorem cos_sin_identity_range_eq_max (θ : ℝ) (p : EuclideanPlane) : cosSin (θ + π) p = -cosSin θ p := by
  simp only [cosSin, cos_add_pi, sin_add_pi]; ring

theorem norm_eq_pow_range_eq_max (p : EuclideanPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_pow (p : EuclideanPlane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_eq_pow_range_eq_max, sqrt_sq (norm_nonneg p)]

theorem cos_sin_le_norm (θ : ℝ) (p : EuclideanPlane) : |cosSin θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [norm_eq_pow_range_eq_max, cosSin]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem cos_sin_bound_convex_hull_perimeters (θ : ℝ) (p q : EuclideanPlane) : cosSin θ p ≤ cosSin θ q + dist p q := by
  have h := (le_abs_self _).trans (cos_sin_le_norm θ (p - q))
  rw [cos_sin_identity, ← dist_eq_norm] at h
  linarith

theorem continuous_gt_cos_sin (p : EuclideanPlane) : Continuous fun θ => cosSin θ p := by
  unfold cosSin; fun_prop

theorem continuous_cos_sin (θ : ℝ) : Continuous (cosSin θ) := by
  unfold cosSin; fun_prop

theorem cos_sin_bound_range_eq_max (θ θ' : ℝ) (p : EuclideanPlane) : cosSin θ p ≤ cosSin θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, cosSin, cosSin]
  linarith

section sets
variable {K K' : Set EuclideanPlane} {θ : ℝ}

theorem bdd_above_cos_sin (hK : IsBounded K) (θ : ℝ) : BddAbove (cosSin θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((cos_sin_le_norm θ p).trans (hR p hp))

theorem cos_sin_bound (hK : IsBounded K) {p : EuclideanPlane} (hp : p ∈ K) (θ : ℝ) : cosSin θ p ≤ value_eq_zero_range K θ :=
  le_csSup (bdd_above_cos_sin hK θ) ⟨p, hp, rfl⟩

theorem c_bound_range_eq_max (hNeInProof : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, cosSin θ p ≤ c) : value_eq_zero_range K θ ≤ c :=
  csSup_le (hNeInProof.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem empty_identity_range_eq_max : value_eq_zero_range ∅ = fun _ => 0 := by
  funext θ; simp [value_eq_zero_range]

theorem c_bound_hk_le (h : K ⊆ K') (hNeInProof : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : value_eq_zero_range K θ ≤ value_eq_zero_range K' θ :=
  c_bound_range_eq_max hNeInProof fun _ hp => cos_sin_bound hK' (h hp) θ

theorem cos_sin_identity_euclidean_plane (p : EuclideanPlane) (θ : ℝ) : value_eq_zero_range {p} θ = cosSin θ p := by simp [value_eq_zero_range]

theorem periodic_in_proof (K : Set EuclideanPlane) : Function.Periodic (value_eq_zero_range K) (2 * π) := fun θ => by
  have : cosSin (θ + 2 * π) = cosSin θ := by
    funext p; simp only [cosSin, cos_add_two_pi, sin_add_two_pi]
  rw [value_eq_zero_range, value_eq_zero_range, this]

theorem continuous_in_proof_range_eq_max (hK : IsBounded K) : Continuous (value_eq_zero_range K) := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [empty_identity_range_eq_max]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => c_bound_range_eq_max hNeInProof fun p hp => ?_).continuous
  have h1 := cos_sin_bound_range_eq_max θ θ' p
  have h2 := cos_sin_bound hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem has_finite_support_gt (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    value_eq_zero_range (K + K') θ = value_eq_zero_range K θ + value_eq_zero_range K' θ := by
  have himage : cosSin θ '' (K + K') = cosSin θ '' K + cosSin θ '' K' :=
    Set.image_image2_distrib (cos_sin_identity_convex_hull_perimeters θ)
  rw [value_eq_zero_range, himage, csSup_add (h.image _) (bdd_above_cos_sin hK θ) (h'.image _) (bdd_above_cos_sin hK' θ)]
  rfl

open Pointwise in
theorem mul_identity_range_eq_max (K : Set EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : value_eq_zero_range (t • K) θ = t * value_eq_zero_range K θ := by
  have himage : cosSin θ '' (t • K) = t • cosSin θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => cos_sin_identity_hv_impl θ t p
  rw [value_eq_zero_range, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem convex_hull_identity_range_eq_max (hK : IsBounded K) : value_eq_zero_range (convexHull ℝ K) = value_eq_zero_range K := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (c_bound_range_eq_max hNeInProof.convexHull fun p hp => ?_)
    (c_bound_hk_le (subset_convexHull ℝ K) hNeInProof (isBounded_convexHull.2 hK) θ)
  have hlinImpl : IsLinearMap ℝ (cosSin θ) := ⟨cos_sin_identity_convex_hull_perimeters θ, cos_sin_identity_hv_impl θ⟩
  exact convexHull_min (fun q hq => cos_sin_bound hK hq θ) (convex_halfSpace_le hlinImpl (value_eq_zero_range K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem is_bounded_range (y : V → EuclideanPlane) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem cos_sin_le_range (y : V → EuclideanPlane) (v : V) (θ : ℝ) : cosSin θ (y v) ≤ value_eq_zero_range (Set.range y) θ :=
  cos_sin_bound (is_bounded_range y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem range_le_c [Nonempty V] {y : V → EuclideanPlane} {c : ℝ} (h : ∀ v, cosSin θ (y v) ≤ c) :
    value_eq_zero_range (Set.range y) θ ≤ c :=
  c_bound_range_eq_max (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_range (y : V → EuclideanPlane) : Continuous (value_eq_zero_range (Set.range y)) :=
  continuous_in_proof_range_eq_max (is_bounded_range y)

omit [Fintype V] in
theorem range_eq_cos (y : V → EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [value_eq_zero_range, ← Set.range_comp]
  rfl

theorem range_identity_range_eq_max [Nonempty V] (y : V → EuclideanPlane) (c : EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range fun v => y v + c) θ = value_eq_zero_range (Set.range y) θ + cosSin θ c := by
  refine le_antisymm (range_le_c fun v => ?_) (le_sub_iff_add_le.1 (range_le_c fun v => ?_))
  · rw [cos_sin_identity_convex_hull_perimeters]
    exact add_le_add_left (cos_sin_le_range y v θ) _
  · rw [le_sub_iff_add_le, ← cos_sin_identity_convex_hull_perimeters]
    exact cos_sin_le_range (fun v => y v + c) v θ

theorem range_eq_max_nonempty [Nonempty V] (y : V → EuclideanPlane) (b : EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range fun o : Option V => o.elim b y) θ = max (cosSin θ b) (value_eq_zero_range (Set.range y) θ) := by
  refine le_antisymm (range_le_c ?_) (max_le ?_ (range_le_c fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (cos_sin_le_range y v θ).trans (le_max_right _ _)
  · exact cos_sin_le_range (fun o : Option V => o.elim b y) none θ
  · exact cos_sin_le_range (fun o : Option V => o.elim b y) (some v) θ

theorem range_eq_max (p q : EuclideanPlane) (θ : ℝ) : value_eq_zero_range (Set.range ![p, q]) θ = max (cosSin θ p) (cosSin θ q) := by
  refine le_antisymm (range_le_c fun i => ?_)
    (max_le (cos_sin_le_range ![p, q] 0 θ) (cos_sin_le_range ![p, q] 1 θ))
  fin_cases i <;> simp

theorem range_eq_max_euclidean_plane (p q r : EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range ![p, q, r]) θ = max (cosSin θ p) (max (cosSin θ q) (cosSin θ r)) := by
  refine le_antisymm (range_le_c fun i => ?_) (max_le (cos_sin_le_range ![p, q, r] 0 θ)
    (max_le (cos_sin_le_range ![p, q, r] 1 θ) (cos_sin_le_range ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end ArithmeticProofFramework.FlatRealization.SinCosTheory
