-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory

structure AntiAntitoneIocPfData (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def sSupPfPe (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem s_sup_eq_a {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : sSupPfPe e h = a := by
  rw [sSupPfPe, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AntiAntitoneIocPfData
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AntiAntitoneIocPfData E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem value_nonneg_labelled_tensor (p : AntiAntitoneIocPfData E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem e_nonneg_pf_pe (p : AntiAntitoneIocPfData E e) : 0 ≤ E := (p.value_nonneg_labelled_tensor 0).trans (p.le 0)

theorem s_sup_iff (p : AntiAntitoneIocPfData E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ sSupPfPe e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, is_open_mem_target⟩ := p.left (sSupPfPe e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSupPfPe e h) hε)
  exact (le_of_le_of_eq hs (is_open_mem_target s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem antitone_on_s_sup (p : AntiAntitoneIocPfData E e) : AntitoneOn (sSupPfPe e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.s_sup_iff h₁ _).2 (le.trans ((p.s_sup_iff h₂ _).1 le_rfl))

theorem a_e_measurable_s_sup (p : AntiAntitoneIocPfData E e) : AEMeasurable (sSupPfPe e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitone_on_s_sup

theorem pts_le_eval (p : AntiAntitoneIocPfData E e) : ∃ C, ∀ h ∈ Ioc 0 E, |sSupPfPe e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.s_sup_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.s_sup_iff hh b).1 le).trans_eq (hb b le_rfl))

theorem integrable_on_gt_s_sup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntegrableOn (fun h => sSupPfPe e h * sSupPfPe e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.pts_le_eval
  obtain ⟨C', hC'⟩ := p'.pts_le_eval
  refine (integrable_const (C * C')).mono' (p.a_e_measurable_s_sup.mul p'.a_e_measurable_s_sup).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem interval_integrable_gt_s_sup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntervalIntegrable (fun h => sSupPfPe e h * sSupPfPe e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.e_nonneg_pf_pe).2 (p.integrable_on_gt_s_sup p')

def castGtNeSec (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (sSupPfPe e h, sSupPfPe e' h)

instance : IsFiniteMeasure (castGtNeSec E e e') := by unfold castGtNeSec; infer_instance

theorem real_eq_min (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (s t : ℝ) :
    (castGtNeSec E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have dist_bound_mul_mem_of_real : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (sSupPfPe e h, sSupPfPe e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.s_sup_iff hh s).1 h₁, (p'.s_sup_iff hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.s_sup_iff hh s).2 h₁, (p'.s_sup_iff hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, castGtNeSec, Measure.map_apply_of_aemeasurable (p.a_e_measurable_s_sup.prodMk p'.a_e_measurable_s_sup) dist_bound_mul_mem_of_real,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.value_nonneg_labelled_tensor s) (p'.value_nonneg_labelled_tensor t))]

theorem integrable_iff (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (castGtNeSec E e e') :=
  (integrable_map_measure (by fun_prop) (p.a_e_measurable_s_sup.prodMk p'.a_e_measurable_s_sup)).2 (p.integrable_on_gt_s_sup p')

theorem integral_eq_s_sup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    ∫ z, z.1 * z.2 ∂castGtNeSec E e e' = ∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e' h := by
  rw [castGtNeSec, integral_map (p.a_e_measurable_s_sup.prodMk p'.a_e_measurable_s_sup) (by fun_prop),
    intervalIntegral.integral_of_le p.e_nonneg_pf_pe]

theorem s_sup_identity_pf_pe (valuation_lt_one_gaussian_real_dist_condition_mono : AntiAntitoneIocPfData E e) (pe' : AntiAntitoneIocPfData E e') (pf : AntiAntitoneIocPfData F f) (pf' : AntiAntitoneIocPfData F f')
    (subringPfPe : AntiAntitoneIocPfData G g) (pfInProof : AntiAntitoneIocPfData G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, sSupPfPe g h * sSupPfPe g' h =
      (∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e' h) + ∫ h in (0 : ℝ)..F, sSupPfPe f h * sSupPfPe f' h := by
  have sum : castGtNeSec G g g' = castGtNeSec E e e' + castGtNeSec F f f' := L2Filtration.gen_measurable_space_eq fun s t => by
    rw [measureReal_add_apply, subringPfPe.real_eq_min pfInProof, valuation_lt_one_gaussian_real_dist_condition_mono.real_eq_min pe', pf.real_eq_min pf', h]
  rw [← subringPfPe.integral_eq_s_sup pfInProof, ← valuation_lt_one_gaussian_real_dist_condition_mono.integral_eq_s_sup pe', ← pf.integral_eq_s_sup pf', sum,
    integral_add_measure (valuation_lt_one_gaussian_real_dist_condition_mono.integrable_iff pe') (pf.integrable_iff pf')]

theorem s_sup_identity_partition_paths (valuation_lt_one_gaussian_real_dist_condition_mono : AntiAntitoneIocPfData E e) (pf : AntiAntitoneIocPfData F f) (subringPfPe : AntiAntitoneIocPfData G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, sSupPfPe g h * sSupPfPe g h =
      (∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e h) + ∫ h in (0 : ℝ)..F, sSupPfPe f h * sSupPfPe f h := by
  refine s_sup_identity_pf_pe valuation_lt_one_gaussian_real_dist_condition_mono valuation_lt_one_gaussian_real_dist_condition_mono pf pf subringPfPe subringPfPe fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (subringPfPe.anti st), min_eq_right (valuation_lt_one_gaussian_real_dist_condition_mono.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (subringPfPe.anti st), min_eq_left (valuation_lt_one_gaussian_real_dist_condition_mono.anti st), min_eq_left (pf.anti st), h]

theorem interval_integral_integral_of_le_le (p : AntiAntitoneIocPfData E e) (h : ∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.e_nonneg_pf_pe, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrable_on_gt_s_sup p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, sSupPfPe e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.value_nonneg_labelled_tensor t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.s_sup_iff ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, is_open_mem_target⟩ := p.left t
    rw [← is_open_mem_target (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.value_nonneg_labelled_tensor _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.s_sup_iff ⟨(p.value_nonneg_labelled_tensor _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem s_sup_identity (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * sSupPfPe e h - sSupPfPe e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e h) +
      (∫ h in (0 : ℝ)..E, sSupPfPe e' h * sSupPfPe e' h) - 2 * c * ∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e' h := by
  have i₁ := (p.interval_integrable_gt_s_sup p).const_mul (c ^ 2)
  have i₂ := p'.interval_integrable_gt_s_sup p'
  have i₃ := (p.interval_integrable_gt_s_sup p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem s_sup_bound_pf_pe (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    (∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e h) * ∫ h in (0 : ℝ)..E, sSupPfPe e' h * sSupPfPe e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, sSupPfPe e h * sSupPfPe e' h) (c := ∫ h in (0 : ℝ)..E, sSupPfPe e' h * sSupPfPe e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * sSupPfPe e h - sSupPfPe e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.e_nonneg_pf_pe fun _ _ => sq_nonneg _
      rw [p.s_sup_identity p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end AntiAntitoneIocPfData
end ArithmeticProofFramework.RenamingLeBotIffTheory
