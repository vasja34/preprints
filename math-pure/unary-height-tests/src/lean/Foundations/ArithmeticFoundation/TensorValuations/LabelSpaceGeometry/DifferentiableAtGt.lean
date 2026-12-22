-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatHG

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem add_bound_eq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.add_bound_comap_submodule x y w
  have h2 := F.add_bound_comap_submodule y x w
  rw [F.or_comm_eq y x] at h2
  linarith

theorem convex_icc_eq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.or_comm_eq w x, F.or_comm_eq w y, add_bound_eq F h]

theorem value_eq_zero_differentiable_at_gt (F : TensorValuation P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem b_bound_differentiable_at_gt (F : TensorValuation P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.value_nonneg_comap_submodule x y) hb two_ne_zero).1 h

theorem add_bound_differentiable_at_gt (F : TensorValuation P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcnImpl := F.dist_bound_power_estimates hr h₁ h₂ z
  have t1 := F.add_bound_comap_submodule x v z
  have t2 := F.add_bound_comap_submodule v x z
  rw [F.or_comm_eq v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine b_bound_differentiable_at_gt F (add_nonneg (mul_nonneg h0 (F.value_nonneg_comap_submodule ..)) (mul_nonneg hr.1 (F.value_nonneg_comap_submodule ..))) ?_
  nlinarith

variable (G : IccMaxData P)

theorem mul_identity_differentiable_at_gt (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.a_mem_intermediate_field p q r) = r * G.d p q :=
  (G.hIccEqMul p q r hr).1

theorem mul_identity_label_space_geometry (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.a_mem_intermediate_field p q r) q = (1 - r) * G.d p q :=
  (G.hIccEqMul p q r hr).2

theorem left_mem_icc_zero_le_one_eq (p q : P) : G.d (G.a_mem_intermediate_field p q 0) p = 0 := by
  rw [G.or_comm_eq, mul_identity_differentiable_at_gt G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem pow_bound_in_proof_differentiable_at_gt (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.a_mem_intermediate_field p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.dist_bound_power_estimates hr (mul_identity_differentiable_at_gt G p q hr) (mul_identity_label_space_geometry G p q hr) z

theorem value_eq_zero_symm {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.a_mem_intermediate_field p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcnImpl := pow_bound_in_proof_differentiable_at_gt G p q hr c
  rw [G.or_comm_eq q c] at hcnImpl
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.value_nonneg_comap_submodule ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.value_nonneg_comap_submodule ..) h₂ 2) hr.1
  rw [G.or_comm_eq]
  exact value_eq_zero_differentiable_at_gt _ (by nlinarith)

theorem mul_identity_dist_nonneg (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p q s) = |r - s| * G.d p q := by
  have hD := G.value_nonneg_comap_submodule p q
  refine le_antisymm (b_bound_differentiable_at_gt _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have hcnImpl := pow_bound_in_proof_differentiable_at_gt G p q hr (G.a_mem_intermediate_field p q s)
    rw [mul_identity_differentiable_at_gt G p q hs, G.or_comm_eq q, mul_identity_label_space_geometry G p q hs] at hcnImpl
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.add_bound_comap_submodule p (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p q s)
    have t2 := G.add_bound_comap_submodule p (G.a_mem_intermediate_field p q s) (G.a_mem_intermediate_field p q r)
    rw [mul_identity_differentiable_at_gt G p q hs, mul_identity_differentiable_at_gt G p q hr] at t1 t2
    rw [G.or_comm_eq (G.a_mem_intermediate_field p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem mul_bound_in_proof_label_space_geometry (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p q' r) ≤ r * G.d q q' := by
  have h1 := pow_bound_in_proof_differentiable_at_gt G p q hr (G.a_mem_intermediate_field p q' r)
  have h2 := mul_le_mul_of_nonneg_left (pow_bound_in_proof_differentiable_at_gt G p q' hr q) hr.1
  rw [mul_identity_differentiable_at_gt G p q' hr, G.or_comm_eq q] at h1
  rw [G.or_comm_eq q' q] at h2
  exact b_bound_differentiable_at_gt _ (mul_nonneg hr.1 (G.value_nonneg_comap_submodule ..)) (by linarith)

theorem mul_bound_in_proof_differentiable_at_gt (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := pow_bound_in_proof_differentiable_at_gt G p q hr (G.a_mem_intermediate_field p' q r)
  have h2 := mul_le_mul_of_nonneg_left (pow_bound_in_proof_differentiable_at_gt G p' q hr p) h0
  rw [G.or_comm_eq q, mul_identity_label_space_geometry G p' q hr, G.or_comm_eq p] at h1
  rw [G.or_comm_eq p' p, G.or_comm_eq q p] at h2
  exact b_bound_differentiable_at_gt _ (mul_nonneg h0 (G.value_nonneg_comap_submodule ..)) (by linarith)

theorem add_bound_dist_nonneg (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.add_bound_comap_submodule (G.a_mem_intermediate_field p q r) (G.a_mem_intermediate_field p q' r) (G.a_mem_intermediate_field p' q' r)
  linarith [mul_bound_in_proof_label_space_geometry G p q q' hr, mul_bound_in_proof_differentiable_at_gt G p p' q' hr]

theorem convex_on_gt_dist_nonneg (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.a_mem_intermediate_field a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.or_comm_eq q, G.or_comm_eq q, G.or_comm_eq q]
  refine add_bound_differentiable_at_gt _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [mul_identity_dist_nonneg G a b hs hm, mul_identity_dist_nonneg G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [mul_identity_dist_nonneg G a b hm ht, mul_identity_dist_nonneg G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem differentiable_at_gt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.a_mem_intermediate_field a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.value_nonneg_comap_submodule a b⟩ (fun s => G.d q (G.a_mem_intermediate_field a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.add_bound_comap_submodule q (G.a_mem_intermediate_field a b s) (G.a_mem_intermediate_field a b t)
    have t2 := G.add_bound_comap_submodule q (G.a_mem_intermediate_field a b t) (G.a_mem_intermediate_field a b s)
    rw [G.or_comm_eq (G.a_mem_intermediate_field a b t)] at t2
    rw [mul_identity_dist_nonneg G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
