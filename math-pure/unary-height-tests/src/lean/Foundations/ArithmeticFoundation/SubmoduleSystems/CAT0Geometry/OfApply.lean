-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.SubmoduleEqTop
import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.IntegralMajorants

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

def oneLeValuation (β γ : ℝ) : L2Point L := (F.shift β).degreeOfLeN (G.shift γ)
def term (τ s : ℝ) : L2Point L := oneLeValuation F G (τ * s) (-(1 - τ) * s)
def of_applyInProof (τ a δ : ℝ) : ℕ → L2Point L
  | 0 => term F G τ a
  | k + 1 => (of_applyInProof τ a δ k).submoduleEqTop (term F G τ (a + (k + 1) * δ))
def aevalEqRange (s : ℝ) : ℝ := ((F.shift s).degreeOfLeN G).integralIdentity
def contDiffAtIdentity (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).degreeOfLeN G) ^ 2 - 2 * (1 - τ) * (s * aevalEqRange F G s - ∫ r in (0:ℝ)..s, aevalEqRange F G r)

theorem exp_le_range_of_apply (β γ : ℝ) : (oneLeValuation F G β γ).pt = ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt := rfl

theorem shift_identity_of_apply (β γ : ℝ) : oneLeValuation F G β γ = ((F.shift (β - γ)).degreeOfLeN G).shift γ :=
  L2Point.ext (by simp only [exp_le_range_of_apply, shift_identity_lub_dir, order_iso_eq, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem dist_identity_of_apply (β γ : ℝ) : dist H (oneLeValuation F G β γ) ^ 2 = dist H ((F.shift (β - γ)).degreeOfLeN G) ^ 2 +
    2 * γ * (aevalEqRange F G (β - γ) - H.integralIdentity) + γ ^ 2 * rank L := by
  rw [shift_identity_of_apply, dist_comm, dist_identity_isometry, dist_comm, aevalEqRange]

theorem dist_identity_cat0_geometry (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).degreeOfLeN G) ^ 2 -
    2 * (1 - τ) * s * (aevalEqRange F G s - H.integralIdentity) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_identity_of_apply, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem ioc_identity (s : ℝ) : aevalEqRange F G s = G.integralIdentity - shiftedRelativeRank G F s := by
  simp only [aevalEqRange, integralIdentity, shiftedRelativeRank, rel, order_iso_eq, shift_identity_lub_dir, inf_comm G.pt, sub_sub_cancel]

theorem shift_identity_cat0_geometry (r : ℝ) : (F.shift (-r)).degreeOfLeN G = ((G.shift r).degreeOfLeN F).shift (-r) :=
  L2Point.ext (by simp only [shift_identity_lub_dir, order_iso_eq, OrderIso.map_inf, shift_eq_a_l2_point, inf_comm])

theorem rank_identity_of_apply (r : ℝ) : aevalEqRange F G (-r) = aevalEqRange G F r - r * rank L := by
  rw [aevalEqRange, shift_identity_cat0_geometry, integral_identity_identity_l2_point, aevalEqRange]; ring

theorem monotone_in_proof_of_apply : Monotone (aevalEqRange F G) := fun _ _ h => strict_monotone_le (inf_le_inf_right _ (F.monotone_gt_shift h))

theorem continuous_in_proof_cat0_geometry : Continuous (aevalEqRange F G) := continuous_integral_identity.comp (continuous_gt_shift F G)

theorem continuous_in_proof_of_apply (τ : ℝ) : Continuous (contDiffAtIdentity F G H τ) := by
  have h₁ := continuous_gt_shift F G
  have h₂ := continuous_in_proof_cat0_geometry F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, aevalEqRange F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold contDiffAtIdentity
  fun_prop

theorem continuous_gt_dist (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_gt_shift F G
  have h₂ := continuous_in_proof_cat0_geometry F G
  simp only [dist_identity_cat0_geometry]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem term_le_of_apply (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (of_applyInProof F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [of_applyInProof]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem of_apply_le_enn_real {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (of_applyInProof F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [of_applyInProof] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem of_apply_eq_add (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (of_applyInProof F G τ a δ k).degreeOfLeN (term F G τ (a + (k + 1) * δ)) =
      oneLeValuation F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (of_applyInProof F G τ a δ k).pt ≤ ShiftLattice.shift (τ * (a + k * δ)) F.pt := of_apply_le_enn_real F G fun j hj =>
    inf_le_left.trans (F.monotone_gt_shift (by have := hτ.1; gcongr))
  refine L2Point.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (term_le_of_apply F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotone_gt_shift (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotone_gt_shift (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem coeff_le_card (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (oneLeValuation F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ contDiffAtIdentity F G H τ s - contDiffAtIdentity F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotone_in_proof_of_apply F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, aevalEqRange F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, aevalEqRange F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotone_in_proof_of_apply F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist_identity_cat0_geometry, dist_identity_of_apply, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, contDiffAtIdentity, contDiffAtIdentity]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem dist_bound_of_apply (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (of_applyInProof F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (contDiffAtIdentity F G H τ (a + (j + 1) * δ) - contDiffAtIdentity F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [of_applyInProof]
  | succ k ih =>
    have sub := dist_bound_submodule_eq_top H (of_applyInProof F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := coeff_le_card F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [of_apply_eq_add F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, of_applyInProof]
    linarith

theorem rel_le_rank_of_apply (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_bound_enn_real (inf_le_left : (term F G τ s).pt ≤ _) _).trans (rel_le_rank F (τ * s) (τ * t))
  have h₂ := (rel_bound_enn_real (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (rel_le_rank G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_bound_measured_systems ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem dist_identity_term (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).degreeOfLeN F) ^ 2 + τ * dist H ((F.shift c).degreeOfLeN G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, shiftedRelativeRank F G r) - c * shiftedRelativeRank F G c) + ((∫ r in (0:ℝ)..c, shiftedRelativeRank G F r) - c * shiftedRelativeRank G F c))) := by
  have right : ∀ F G : L2Point L, ∫ r in (0:ℝ)..c, aevalEqRange F G r = c * G.integralIdentity - ∫ r in (0:ℝ)..c, shiftedRelativeRank G F r := fun F G => by
    simp only [ioc_identity]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (antitone_in_proof_det_gt_from_blocks G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), aevalEqRange F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, aevalEqRange G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (aevalEqRange F G)
    simp only [rank_identity_of_apply] at flip
    rw [intervalIntegral.integral_sub (monotone_in_proof_of_apply G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have signIdentity : dist H ((F.shift (-c)).degreeOfLeN G) ^ 2 =
      dist H ((G.shift c).degreeOfLeN F) ^ 2 - 2 * c * (aevalEqRange G F c - H.integralIdentity) + c ^ 2 * rank L := by
    rw [shift_identity_cat0_geometry, dist_comm, dist_identity_isometry, dist_comm, aevalEqRange]; ring
  rw [dist_identity_cat0_geometry, contDiffAtIdentity, contDiffAtIdentity, signIdentity, left, right, right, rank_identity_of_apply, ioc_identity, ioc_identity]
  ring

theorem tendsto_gt_log_bound (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : L2Point L => tendsto_gt_at_top_integral_majorants (antitone_in_proof_det_gt_from_blocks F G) (value_nonneg_det_gt_from_blocks F G) (integrable_on_ioi F G)
  have is_open_mem_target := fun F G : L2Point L => (tendsto_const_nhds (x := H).dist (tendsto_gt_shift F G)).pow 2
  simp only [dist_identity_term]
  rw [dist_eq_submodule F G, integral_add (integrable_on_ioi F G) (integrable_on_ioi G F)]
  exact (((is_open_mem_target G F).const_mul _).add ((is_open_mem_target F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
