-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DifferentiableAtGt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem dist_eq_pow_dist_condition (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_identity_dist (p q z : EuclideanPlane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_eq_pow_dist_condition, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_eq_sub_dist_condition (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_eq_pow_dist_condition]

theorem dist_identity_label_space_geometry (p q : EuclideanPlane) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_identity_dist, dist_self, dist_comm q p]
  ring

theorem dist_identity_dist_condition (p q : EuclideanPlane) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_identity_dist, dist_self]
  ring

def DistConditionLabelSpaceGeometry (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem dist_condition (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    DistConditionLabelSpaceGeometry F γ x X := fun t => by
  refine (pow_left_inj₀ (F.value_nonneg_comap_submodule ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have hfarImpl : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have hcnImpl := F.dist_bound_power_estimates (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, hfarImpl]; ring)
    (by rw [hγ, hγ, hfarImpl, show s - (2 * s - t) = t - s by ring]; ring) x
  have ihDistCondition := hle (2 * s - t)
  rw [F.or_comm_eq (γ s), F.or_comm_eq (γ t), F.or_comm_eq (γ _) x, hs, hγ, sq_abs] at hcnImpl
  simp only [dist_eq_pow_dist_condition, Matrix.cons_val_zero, Matrix.cons_val_one] at hcnImpl ihDistCondition ⊢
  linarith

variable (G : IccMaxData P) {γ : ℝ → P}

theorem DistConditionLabelSpaceGeometry.a_mem_intermediate_field (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hq : DistConditionLabelSpaceGeometry G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    DistConditionLabelSpaceGeometry G.toTensorValuation γ (G.a_mem_intermediate_field (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine dist_condition _ hγ (fun t => ?_) s ?_
  · have := pow_bound_in_proof_differentiable_at_gt G (γ s) q hl (γ t)
    rwa [hγ, hq, G.or_comm_eq (γ s) q, hq, ← dist_eq_sub_dist_condition, dist_comm Q !₂[s, 0], ← dist_identity_dist] at this
  · rw [G.or_comm_eq, mul_identity_differentiable_at_gt G _ _ hl, G.or_comm_eq, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_identity_label_space_geometry _ _ hl.1]

theorem DistConditionLabelSpaceGeometry.dist_identity_tensor_valuation {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx : DistConditionLabelSpaceGeometry F γ x X) (hy : DistConditionLabelSpaceGeometry F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [add_bound_eq F hz, F.or_comm_eq, hy, ← hX, dist_comm]

theorem DistConditionLabelSpaceGeometry.filter_le_dist (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane} (hx : DistConditionLabelSpaceGeometry G.toTensorValuation γ x X)
    (hy : DistConditionLabelSpaceGeometry G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.dist_identity_tensor_valuation hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.or_comm_eq]; exact (hy.dist_identity_tensor_valuation hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hPowIdentityDistCondition : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := pow_bound_in_proof_differentiable_at_gt G x (γ u) hσ1 (G.a_mem_intermediate_field y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (pow_bound_in_proof_differentiable_at_gt G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (pow_bound_in_proof_differentiable_at_gt G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.or_comm_eq x (G.a_mem_intermediate_field ..), G.or_comm_eq (γ u), hx] at c0
  rw [G.or_comm_eq (γ 0), hx, hy, G.or_comm_eq y x] at c1
  rw [hy, hy, hγ, ← dist_eq_sub_dist_condition] at c2
  have e0 := dist_identity_dist X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane)) σ
  rw [hPowIdentityDistCondition, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_identity_dist, dist_identity_dist, dist_comm Y X, dist_comm _ X] at e0
  have hdefImpl : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.a_mem_intermediate_field x (γ u) σ) (G.a_mem_intermediate_field y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right hdefImpl (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.value_nonneg_comap_submodule ..) two_ne_zero).1 hsq

theorem dist_identity_euclidean_plane (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : DistConditionLabelSpaceGeometry G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field (γ s) q l) (G.a_mem_intermediate_field (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.a_mem_intermediate_field G hγ s hl
  have h2 := hq.a_mem_intermediate_field G hγ t hm
  refine le_antisymm (b_bound_differentiable_at_gt _ dist_nonneg ?_)
    (h1.filter_le_dist G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have hcnImpl := pow_bound_in_proof_differentiable_at_gt G (γ s) q hl (G.a_mem_intermediate_field (γ t) q m)
  rw [G.or_comm_eq (γ s), h2, G.or_comm_eq q, mul_identity_label_space_geometry G _ _ hm, G.or_comm_eq (γ t), G.or_comm_eq (γ s), hq, hq] at hcnImpl
  rw [dist_identity_dist, dist_comm Q, dist_identity_dist_condition _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact hcnImpl

theorem exists_differentiable_on_exp (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : DistConditionLabelSpaceGeometry G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.a_mem_intermediate_field (γ s) q l := by
  refine ⟨fun w => G.a_mem_intermediate_field (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : EuclideanPlane, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [dist_identity_euclidean_plane G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem sum_le_dist_dist_condition {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1Impl : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v hvImpl α β hα hβ hsum => ?_⟩
    have hm := hH hu hvImpl hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have hAddBoundComapSubmodule : β ≤ 1 := by linarith
    have hcnImpl := F.dist_bound_power_estimates (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, hAddBoundComapSubmodule⟩
      (by rw [hf _ hu _ hm, hf _ hu _ hvImpl, dist_identity_label_space_geometry _ _ hβ])
      (by rw [hf _ hm _ hvImpl, hf _ hu _ hvImpl, dist_identity_dist_condition _ _ hAddBoundComapSubmodule]) p
    rw [hf _ hu _ hvImpl] at hcnImpl
    simp only [smul_eq_mul, dist_identity_dist]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) hl1Impl fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.or_comm_eq p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
