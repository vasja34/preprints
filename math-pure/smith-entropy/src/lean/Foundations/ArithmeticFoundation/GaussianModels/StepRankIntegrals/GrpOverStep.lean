-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.CmpPure
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistEqShift

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem
namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem integral_identity_identity_grp_over_step_step_rank_integrals {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toLatticeSystem.logIndex (A ⊔ B) + T.toLatticeSystem.logIndex (A ⊓ B) = T.toLatticeSystem.logIndex A + T.toLatticeSystem.logIndex B :=
  LatticeSystem.add_identity_lattice_system (N := T.toLatticeSystem) ⟨A, hA⟩ ⟨B, hB⟩

theorem integral_identity_le_dist (F G : T.toLatticeSystem.X) : |T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex G.pt.1| ≤ dist F G := by
  have h := (RealValuedLattice.sub_bound F.pt G.pt).trans (L2Point.rank_bound F G)
  rwa [rank_eq_one_cmp_pure, Real.sqrt_one, one_mul] at h

theorem dist_card_unit {S : T.Sub Unit} (hS : T.IsPure S) (F G : T.toLatticeSystem.X) :
    |T.limUnderAtTopBoundedDegree S F.pt.1 - T.limUnderAtTopBoundedDegree S G.pt.1| ≤ dist F G := by
  have h₁ := sub_le_card_bounded_degree hS F.pt.2 G.pt.2
  have h₂ := sub_le_card_bounded_degree hS G.pt.2 F.pt.2
  have h₃ := rel_le_dist_bounded_degree F G
  have h₄ := rel_le_dist_bounded_degree G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem integral_identity_identity_grp_over_step {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limUnderAtTopBoundedDegree T.o n = T.toLatticeSystem.logIndex n := by
  simpa [n_identity] using card_identity_bounded_degree (ι := Unit) hn

theorem bounded_degree_grp_over_step {φ : ℝ} (hφ : 0 ≤ φ) : T.BoundedDegreeImpl T.o φ :=
  ⟨T.scale_le φ hφ _ lub_mem, (s_identity lub_mem).ge.trans (sub_add_cancel_sub_nonneg_le (neg_nonpos.2 hφ) lub_mem)⟩

theorem pure_sub_nonneg_eq {S : T.Sub Unit} (hS : T.IsPure S) {φ M : ℝ} (h : φ ≤ M) :
    T.scale (-M) S ⊓ T.scale (-φ) T.o = T.scale (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [n_identity] at pure
  rw [show -φ = -M + (M - φ) by ring, single_eq_mul _ _ lub_mem, single_eq_mul _ _ hS.1,
    ← inf_mem_hs_eq _ hS.1 (T.scale_mem_C _ _ lub_mem), pure]

private theorem integral_identity_identity_unit {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.IsPure S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.BoundedDegreeImpl n φ) (hM : φ ≤ M) (low : T.scale (-φ) S ≤ G) (high : G ≤ T.scale (-M) S ⊔ T.scale φ T.o) :
    T.toLatticeSystem.logIndex (n ⊓ G) = T.limUnderAtTopBoundedDegree S n + (T.toLatticeSystem.logIndex (G ⊓ T.scale φ T.o) - T.toLatticeSystem.logIndex (T.scale φ T.o) +
      T.toLatticeSystem.logIndex (T.scale (-φ) S ⊔ T.scale φ T.o) - φ * T.localRank S) := by
  have hE : T.scale φ T.o ∈ T.L Unit := h_s_tendsto_mem φ n_identity_mem
  have hW : T.scale (-φ) S ⊔ T.scale φ T.o ∈ T.L Unit := by
    simpa only [n_identity] using T.sup_scale_mem_L φ _ (T.scale_mem_C (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.scale φ T.o = n ⊓ (T.scale (-φ) S ⊔ T.scale φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.scale φ T.o) ≤ T.scale (-φ) T.o ⊓ (T.scale (-M) S ⊔ T.scale φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.scale (-φ) S ⊔ T.scale φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, pure_sub_nonneg_eq hS hM]
  have h₁ := integral_identity_identity_grp_over_step_step_rank_integrals ((T.L Unit).inf_mem hn hG) hE
  have h₂ := integral_identity_identity_grp_over_step_step_rank_integrals hn hW
  have h₃ := (comap_distinct_eq_integral_identity_bounded_degree hS hn φ).2
  rw [← comap_distinct_identity hS hn hb.2, n_identity] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [CompleteRankLattice 𝔏] {P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem RangeStepConditionInfMemTerm.integral_identity_eq_grp_over (h : P.RangeStepConditionInfMemTerm s G) (hs : AntiAntitoneLowAntiData s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.BoundedDegreeImpl n φ) (e : s (-φ) = s φ) :
    T.toLatticeSystem.logIndex (n ⊓ G) - T.toLatticeSystem.logIndex (T.o ⊓ G) = T.limUnderAtTopBoundedDegree (P.specialize (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.filter_le_pow
  have high : G ≤ T.scale (-(R + φ)) (P.specialize (s φ)) ⊔ T.scale φ T.o := h.x_le_y fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((monotone_in_proof _ (P.mv_polynomial_ne_is_homogeneous _) lub_mem).2 (P.sub_identity_mono_le _)).trans
        (sub_add_cancel_sub_nonneg_le (by linarith) lub_mem)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((monotone_in_proof _ (P.mv_polynomial_ne_is_homogeneous _) (P.mv_polynomial_ne_is_homogeneous _)).2 (P.specialize.monotone (e ▸ hs.anti h₁))).trans
        (sub_add_cancel_sub_nonneg_le (by linarith) (P.mv_polynomial_ne_is_homogeneous _))).trans le_sup_left
    · rw [top β h₂, P.sub_eq_bot, sub_eq_bot_range_gt_rel]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [integral_identity_identity_unit (P.pure _) (h.app_membership hs) hn hb hM (h.le φ) high,
    integral_identity_identity_unit (P.pure _) (h.app_membership hs) n_identity_mem (bounded_degree_grp_over_step hφ) hM (h.le φ) high, value_eq_zero_bounded_degree (P.pure _)]
  ring

variable (P) in
def grpOverStep (y : L2Filtration 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limUnderAtTopBoundedDegree (P.specialize (y.step β)) n - if β < 0 then T.toLatticeSystem.logIndex n else 0

theorem value_eq_zero_grp_over_step {y : L2Filtration 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.grpOverStep y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [grpOverStep, h₂, P.realize_top, integral_identity_identity_grp_over_step hn, ite_eq_left h₁, sub_self]
  · rw [grpOverStep, h₂, P.sub_eq_bot, sub_eq_zero_bounded_degree hn, ite_eq_right h₁.not_gt, sub_self]

private def stepGrpOverStep (F : T.toLatticeSystem.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toLatticeSystem.logIndex (n ⊓ T.scale (ξ * a) F.pt.1) - T.toLatticeSystem.logIndex (T.o ⊓ T.scale (ξ * a) F.pt.1) -
    if a < 0 then T.toLatticeSystem.logIndex n else 0

private theorem dist_eq_step (F H : T.toLatticeSystem.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist L2Point.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, stepGrpOverStep F H.pt.1 ξ a := by
  have hAevalIffEval : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) -
    val ((L2Point.o : T.toLatticeSystem.X).pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val (L2Point.o : T.toLatticeSystem.X).pt else 0) (-ξ)
  rw [← L2Point.dist_eq_shift, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hAevalIffEval), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hAevalIffEval.le, mul_neg_of_pos_of_neg hAevalIffEval⟩
  have base : val (L2Point.o : T.toLatticeSystem.X).pt = 0 := ShiftLattice.val_base
  have shift : T.scale (ξ * a) F.pt.1 = (ShiftLattice.shift (-ξ * a) F.pt).1 := by rw [shift_identity_cmp_pure, neg_mul, neg_neg]
  simp only [stepGrpOverStep, sign, base, sub_zero, shift, ← shift_neg_neg_eq]
  rfl

private theorem measurable_gt_cons (F : T.toLatticeSystem.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (stepGrpOverStep F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toLatticeSystem.logIndex (m ⊓ T.scale (ξ * a) F.pt.1) := fun m hm a b h =>
    integral_identity_bound_cmp_pure ((T.L Unit).inf_mem hm (h_s_tendsto_mem _ F.pt.2)) ((T.L Unit).inf_mem hm (h_s_tendsto_mem _ F.pt.2))
      (inf_le_inf_left m (sub_add_cancel_sub_nonneg_le (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.L_le_C _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ n_identity_mem).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem step_submonoid_end (F H : T.toLatticeSystem.X) (ξ : ℝ≥0) (a : ℝ) :
    |stepGrpOverStep F H.pt.1 ξ a| ≤ 2 * dist H L2Point.o := by
  have h₁ := (RealValuedLattice.sub_bound _ _).trans ((RealValuedLattice.rel_identity_add_le_add_le H.pt (L2Point.o : T.toLatticeSystem.X).pt
    ⟨_, h_s_tendsto_mem (ξ * a) F.pt.2⟩).trans (L2Point.rank_bound H L2Point.o))
  have h₂ := integral_identity_le_dist H L2Point.o
  rw [rank_eq_one_cmp_pure, Real.sqrt_one, one_mul] at h₁
  rw [show T.toLatticeSystem.logIndex (L2Point.o : T.toLatticeSystem.X).pt.1 = 0 from T.toLatticeSystem.integral_identity_eq_zero Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toLatticeSystem.logIndex H.pt.1 else 0| ≤ dist H L2Point.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [stepGrpOverStep, ← shift_neg_neg_eq, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : L2Filtration 𝔏} {F : T.toLatticeSystem.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem cone_eq_sum (hy : (range y.step).Finite) (h : P.RangeStepConditionInfMemTerm (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : stepGrpOverStep F n ξ a = P.grpOverStep y n a := by
  have hAevalIffEval : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := step_in_proof_of_apply (range_step_bounded_step_filtrations hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [step_bound_in_proof hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.finrank_eq_submodule hs (-(ξ * a))).integral_identity_eq_grp_over (hs.intermediate_field_gt _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [stepGrpOverStep, this, grpOverStep]

variable {γ : ℝ≥0 → T.toLatticeSystem.X} {c : ℝ}

private theorem integral_identity_step_rank_integrals (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepConditionInfMemTerm (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl H.pt.1 φ) :
    limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (step_in_proof_of_apply hy).filter_le_pow
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine b_identity_hst_tendsto_coe_at_top (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => stepGrpOverStep (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H L2Point.o)
    (.of_forall fun ξ => (measurable_gt_cons _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [distHstTendstoCoeAtTop, h₀, dist_eq_step _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact step_submonoid_end _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [cone_eq_sum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), value_eq_zero_grp_over_step H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [cone_eq_sum hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), value_eq_zero_grp_over_step H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [step_identity_of_apply hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (cone_eq_sum hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_in_proof_grp_over_step (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.grpOverStep y n) := by
  have int := integrable_gt_step_dist_le_measure hy (fun S => T.limUnderAtTopBoundedDegree (P.specialize S) n - val S * T.toLatticeSystem.logIndex n)
    (by rw [P.sub_eq_bot, sub_eq_zero_bounded_degree hn, CompleteRankLattice.val_bot, zero_mul, sub_self])
    (by rw [P.realize_top, integral_identity_identity_grp_over_step hn, ← totalRank, P.matrixIdentityCmpPure, one_mul, sub_self])
  refine (int.add ((step_in_proof_of_apply hy).integrable_sub_membership.mul_const (T.toLatticeSystem.logIndex n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, subMembership, grpOverStep, P.matrixIdentityCmpPure]
  split_ifs <;> ring

private theorem continuous_gt_integral (hy : (range y.step).Finite) :
    Continuous fun H : T.toLatticeSystem.X => ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (step_in_proof_of_apply hy).filter_le_pow
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_in_proof_grp_over_step hy H.pt.2) (integrable_in_proof_grp_over_step hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (dist_card_unit (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (integral_identity_le_dist H H')
      rw [indicator_of_mem hβ, grpOverStep, grpOverStep, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, value_eq_zero_grp_over_step H.pt.2 off, value_eq_zero_grp_over_step H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem integral_identity_grp_over_step (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepConditionInfMemTerm (ξ • y).step (γ ξ).pt.1)
    (mvPolynomialEqLam : DistLimUnderCondition γ c) (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) : limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := tendsto_identity_bounded_degree H
  refine tendsto_nhds_unique ((mvPolynomialEqLam.continuous_gt_hst_tendsto_coe_at_top.tendsto H).comp lim)
    ((((continuous_gt_integral hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := bounded_degree_grp_over_step (T := T) (Nat.cast_nonneg φ)
  refine (integral_identity_step_rank_integrals hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework
