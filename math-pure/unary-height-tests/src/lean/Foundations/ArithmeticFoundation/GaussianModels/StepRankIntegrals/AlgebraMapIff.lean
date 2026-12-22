-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ExistsIsLUB
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LimitsOfNonpositiveFunctions

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def algebraMapIff (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.scale (-a) (T.o.pow ι)) ((fun b => T.scale (-b) (A b)) '' Set.Iic c)

theorem upper_bounds_iff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (algebraMapIff A a c) ↔ T.scale (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale (-b) (A b) ≤ U := by
  simp only [algebraMapIff, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem upper_bounds_membership (hA : ∀ b, T.IsPure (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.scale (-d) (T.o.pow ι) ∈ upperBounds (algebraMapIff A a c) :=
  upper_bounds_iff.2 ⟨sub_add_cancel_sub_nonneg_le (neg_le_neg ha) h_ss_identity_mem, fun b hb =>
    ((monotone_in_proof _ (hA b).1 h_ss_identity_mem).2 (hA b).2.1).trans (sub_add_cancel_sub_nonneg_le (neg_le_neg (hb.trans hc)) h_ss_identity_mem)⟩

theorem exists_is_lub_algebra_map_iff (hA : ∀ b, T.IsPure (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (algebraMapIff A a c) N := by
  refine exists_is_lub ?_ (Set.mem_insert _ _) (h_s_tendsto_mem _ (T.pow_mem ι))
    (upper_bounds_membership hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [to_real_add_mem _, T.scale_mem_C _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone_in_proof_algebra_map_iff (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem e_nn_real_le_rel_algebra_map_iff (hA : ∀ b, T.IsPure (A b)) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.localRank (A y)) ≤ T.rel (N y) (N x) := by
  rw [← rel_eq_enn_real_trans (hA y) (sub_nonneg.2 h), ← rel_identity_matrix_z_mod (hA y) (sub_nonneg.2 h),
    ← rel_eq_enn_real (-y) (hA y).1 (to_real_add_mem _), add_identity_matrix_z_mod, show -y + (y - x) = -x by ring]
  exact (T.rel_bound_enn_real ((upper_bounds_iff.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_bound _ ((hN x).2 (upper_bounds_membership hA hx le_rfl)))

theorem rel_le_enn_real_algebra_map_iff (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.localRank (A x)) := by
  obtain ⟨h₁, h₂⟩ := upper_bounds_iff.1 (hN x).1
  have le : N y ≤ N x ⊔ T.scale (-y) (A x) := by
    refine (hN y).2 (upper_bounds_iff.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((monotone_in_proof _ (hA b).1 (hA x).1).2 (anti hbx)).trans (sub_add_cancel_sub_nonneg_le (neg_le_neg hb) (hA x).1))
  rw [← rel_eq_enn_real_trans (hA x) (sub_nonneg.2 h), ← rel_eq_enn_real (-y) (hA x).1 (T.scale_mem_C _ _ (hA x).1),
    ← single_eq_mul _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_bound_enn_real le _).trans ((T.rel_sup_left _ _).trans_le (T.rel_bound _ (h₂ x le_rfl)))

theorem antitone_gt_algebra_map_iff (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) : Antitone fun b => T.localRank (A b) :=
  fun x _ h => e_nn_real_to_real_mono_le (hA x).2.1 (anti h) zero_le_one

theorem integral_identity_eq_card_algebra_map_iff (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toLatticeSystem.logIndex (N c) = a * Fintype.card ι + ∫ b in a..c, T.localRank (A b) := by
  have start : N a = T.scale (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (upper_bounds_membership hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := sub_eq_integral (V := fun c => T.toLatticeSystem.logIndex (N c)) (antitone_gt_algebra_map_iff hA anti) hc
    fun x y hx h => by
      have h₁ := e_nn_real_le_rel_algebra_map_iff hA hN hx h
      have h₂ := rel_le_enn_real_algebra_map_iff hA anti hN h
      rw [rel_eq_enn_real_exists_is_lub (hL y) (hL x) (monotone_in_proof_algebra_map_iff hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (integral_identity_bound (hL y) (hL x) (monotone_in_proof_algebra_map_iff hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, integral_identity_identity_range_gt_rel _ (T.pow_mem ι), LatticeSystem.integral_identity_eq_zero] at main
  linarith
end Window

theorem step_eq_ioc {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem is_lub_eq_ioi (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale (-a) (T.o.pow ι)) (Set.range fun b => T.scale (-b) (A b))) M ∧
      T.toLatticeSystem.logIndex M = ∫ b in Set.Ioi a, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_is_lub_algebra_map_iff hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, integralIdentity⟩ := is_lub_eq_v (a := fun j : ℕ => N j) (fun j => hL j)
    ((monotone_in_proof_algebra_map_iff hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [integral_identity_eq_card_algebra_map_iff hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_gt_algebra_map_iff hA anti).intervalIntegrable step.intervalIntegrable, step_eq_ioc ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, integralIdentity⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((upper_bounds_iff.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem range_eq_card (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM integralIdentity using fun k : ℕ => is_lub_eq_ioi hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.scale (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have sFiniteInProof : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(sub_add_cancel_sub_nonneg_le (Nat.cast_le.2 h) h_ss_identity_mem).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, ballContinuousAt, hScaleAntitoneScaling⟩ := is_glb_eq_v hL sFiniteInProof (lim.congr fun k => (integralIdentity k).symm)
  refine ⟨n, hn, ⟨T.L_le_C ι hn, Set.forall_mem_range.2 fun b => ballContinuousAt.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => s_bound (T.L_le_C ι hn) hB fun k => (ballContinuousAt.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, hScaleAntitoneScaling⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
