-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.ComapAtZero

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {n : T.toSubmoduleSystem.Sub Unit}

theorem integrable_on_ioi_drop {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun (show Set.EqOn f (fun _ => 0) (Ici a) from fun r hr => h r hr) measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.scale (-r) B)).toReal

theorem drop_nonneg (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_eq_drop (A B : T.L Unit) (r : ℝ) : RealValuedLattice.rel A (ShiftLattice.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftLattice.shift r B).1 = T.scale (-r) B.1 := by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf, ← comap_distinct_eq_rel inf_le_left]
  exact (comap_distinct_eq_integral_identity A.2 (A ⊓ ShiftLattice.shift r B).2).symm

theorem max_identity_det_gt_from_blocks (x x' : T.toLatticeSystem.X) (r : ℝ) : L2Point.shiftedRelativeRank x x' r = drop x.pt.1 x'.pt.1 r := rel_eq_drop _ _ r

theorem spec_identity_drop : (ShiftLattice.base : T.L Unit).1 = T.o := SubmoduleSystem.Sub.n_identity T.o

variable {A A' B B' : T.toSubmoduleSystem.Sub Unit}

theorem drop_eq_rel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, s_identity (T.L_le_C _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rel_distinct (T.L_le_C _ hA) (h_s_tendsto_mem (-r) hB))
    (T.rel_bound A (sub_add_cancel_sub_nonneg_le (neg_le_neg h) (T.L_le_C _ hB)))

theorem drop_eq_zero (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.scale (-a) T.o) (h' : T.scale b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.L_le_C _ (submodule_system_sub_mem_comap_at_zero (T := T))
  have : A ≤ T.scale (-r) B :=
    calc A ≤ T.scale (-r + b) T.o := h.trans (sub_add_cancel_sub_nonneg_le (by linarith) ho)
      _ ≤ T.scale (-r) B := by
        rw [single_eq_mul _ _ ho]
        exact (monotone_in_proof _ (T.scale_mem_C _ _ ho) (T.L_le_C _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le this, ENNReal.toReal_zero]

def valuationIdentityDrop (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.scale φ T.o ≤ n) (h' : n ≤ T.scale (-φ) T.o) : T.toLatticeSystem.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.scale_eq_shift_neg (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((s_identity (T.L_le_C _ hn)).ge.trans (sub_add_cancel_sub_nonneg_le (neg_nonpos.2 hs) (T.L_le_C _ hn))).trans this.le
  integrableOn_rel_pt_shift_base := by
    simp only [rel_eq_drop, spec_identity_drop]
    exact integrable_on_ioi_drop (antitone_drop hn submodule_system_sub_mem_comap_at_zero) (a := φ + 0) fun r =>
      drop_eq_zero submodule_system_sub_mem_comap_at_zero h' (s_identity (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)).le
  integrableOn_rel_base_shift_pt := by
    simp only [rel_eq_drop, spec_identity_drop]
    refine integrable_on_ioi_drop (antitone_drop submodule_system_sub_mem_comap_at_zero hn) (a := 0 + φ) fun r => drop_eq_zero hn ?_ h
    rw [neg_zero, s_identity (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)]

theorem rel_le_dist_bounded_degree (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_eq_zero_rel_identity, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := L2Point.univ_eq_enn_real x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, max_identity_det_gt_from_blocks, drop_eq_rel x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem dist_identity_filtration_step_cardinality (x x' : T.toLatticeSystem.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [L2Point.dist_eq_ioi, max_identity_det_gt_from_blocks]

theorem one_point_le_card (x x' : T.toLatticeSystem.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := value_nonneg_comap_at_zero (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_eq_rel x'.pt.2, ← drop_eq_rel x.pt.2]
        exact add_le_add (antitone_drop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitone_drop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rComapEqValuation : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), drop_eq_zero x'.pt.2 h₂ h₁' rComapEqValuation,
          drop_eq_zero x.pt.2 h₂' h₁         rComapEqValuation, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist_identity_filtration_step_cardinality, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toLatticeSystem.X) (φ : ℕ) : T.toLatticeSystem.X :=
  valuationIdentityDrop (n := x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (h_s_tendsto_mem _ submodule_system_sub_mem_comap_at_zero)) (h_s_tendsto_mem _ submodule_system_sub_mem_comap_at_zero)) le_sup_right
    (sup_le inf_le_right (sub_add_cancel_sub_nonneg_le (neg_le_self φ.cast_nonneg) (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)))

theorem trunc_identity_drop (x : T.toLatticeSystem.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o := rfl

theorem tendsto_gt_rel_drop (x : T.toLatticeSystem.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, SubmoduleSystem.Sub.n_identity, trunc_identity_drop]
  rw [add_comm, T.rel_identity_trans inf_le_left]
  exact add_le_add ((T.rel_bound _ le_sup_left).trans_eq (T.rel_inf _ _)) le_rfl

theorem drop_bound (x : T.toLatticeSystem.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.L_le_C _ (submodule_system_sub_mem_comap_at_zero (T := T))
  have hx := T.L_le_C _ x.pt.2
  have hxr : x.pt.1 ≤ T.scale (-r) x.pt.1 := (s_identity hx).ge.trans (sub_add_cancel_sub_nonneg_le (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rel_distinct ho (h_s_tendsto_mem _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rel_distinct hx (h_s_tendsto_mem _ submodule_system_sub_mem_comap_at_zero)) ?_)
  · rw [trunc_identity_drop, T.rel_identity_trans (inf_le_left.trans hxr)]
    exact T.rel_bound_enn_real (T.scale_le _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf x.pt.1 (T.scale (-r) T.o)]
    refine T.rel_bound _ ?_
    rw [trunc_identity_drop, sup_mem_hs_eq _ ((T.C _).inf_mem hx (T.scale_mem_C _ _ ho)) (T.scale_mem_C _ _ ho), inf_mem_hs_eq _ hx (T.scale_mem_C _ _ ho),
      ← single_eq_mul _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (sub_add_cancel_sub_nonneg_le (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendsto_trunc (x : T.toLatticeSystem.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrableOn_rel_pt_shift_base
    have h₂ := x.integrableOn_rel_base_shift_pt
    simp only [rel_eq_drop, spec_identity_drop] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitone_drop (trunc x φ).pt.2 x.pt.2).add (antitone_drop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (drop_nonneg _ _ r) (drop_nonneg _ _ r)
  have hzeroImpl : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_gt_rel_drop x)).congr fun φ => ?_
    rw [drop_eq_rel x.pt.2, drop_eq_rel (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rel_distinct (T.L_le_C _ (trunc x φ).pt.2) x.pt.2) (rel_distinct (T.L_le_C _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact drop_bound x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) hzeroImpl))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_identity_filtration_step_cardinality, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
