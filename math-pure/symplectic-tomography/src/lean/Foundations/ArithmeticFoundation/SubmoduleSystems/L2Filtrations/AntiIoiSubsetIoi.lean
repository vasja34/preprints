-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.L2Filtration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.LeIInfLeISupTheory
open RealValuedLattice CompleteRankLattice

structure LimTendstoAtTopAntiData (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem LimTendstoAtTopAntiData.aeval_iff : LimTendstoAtTopAntiData fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem LimTendstoAtTopAntiData.add {u w : ℝ → ℝ} (hu : LimTendstoAtTopAntiData u) (hw : LimTendstoAtTopAntiData w) : LimTendstoAtTopAntiData fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem LimTendstoAtTopAntiData.algebra_map_in_proof_anti_ioi_subset_ioi {w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) (C : ℝ) : LimTendstoAtTopAntiData fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem LimTendstoAtTopAntiData.eval_le_pow {w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) {k : ℝ} (hk : 0 < k) : LimTendstoAtTopAntiData fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem LimTendstoAtTopAntiData.integrable_on_gt_ioc {v w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have normAddLe : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have is_open_mem_target : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have signIdentity : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (normAddLe.trans (le_of_lt ha))) ha₀
  refine (is_open_mem_target.union signIdentity).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [CompleteRankLattice L]

theorem integrable_on_iff (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem step_gt_lim_tendsto_at_top_anti_data (x : L2Filtration L) : LimTendstoAtTopAntiData fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrableOn_Ioi_mul_val⟩
  have := tendsto_gt_at_top_measured_systems x.anti
  rwa [x.bot, val_bot] at this

theorem step_gt_l2_filtration (x : L2Filtration L) : LimTendstoAtTopAntiData fun a => totalRank L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrable_on_iff _).1 x.integrableOn_Iio_mul_sub_val⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_gt_at_top_congr mono).const_sub (totalRank L)
  rwa [top, totalRank, sub_self] at this

def IioConditionAntiIoiSubsetIoi (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem anti_le_antisymm {s : ℝ → L} (anti : Antitone s) (left : IioConditionAntiIoiSubsetIoi s) {u w : ℝ → ℝ} (hu : LimTendstoAtTopAntiData u)
    (hw : LimTendstoAtTopAntiData w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, totalRank L - val (s (-a)) ≤ w a) :
    IsL2Filtration s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine a_eq_top (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (strict_monotone_le (le_iSup s (-a))) _
  bot := a_eq_bot (ge_of_tendsto hu.lim (hi.mono fun a ha => (strict_monotone_le (iInf_le s a)).trans ha))
  integrableOn_Ioi_mul_val := hu.integrable_on_gt_ioc (fun _ _ h => strict_monotone_le (anti h)) (fun _ => padic_val_rat_nonneg _) hi
  integrableOn_Iio_mul_sub_val := (integrable_on_iff fun a => totalRank L - val (s a)).2 <|
    hw.integrable_on_gt_ioc (fun _ _ h => sub_le_sub_left (strict_monotone_le (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (le_top_ord_nonneg_le _)) lo

theorem anti_step_gt {s : ℝ → L} (anti : Antitone s) (left : IioConditionAntiIoiSubsetIoi s) (x y : L2Filtration L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsL2Filtration s :=
  anti_le_antisymm anti left ((step_gt_lim_tendsto_at_top_anti_data x).eval_le_pow hk) ((step_gt_l2_filtration y).eval_le_pow hk) (hi.mono fun _ h => strict_monotone_le h)
    (lo.mono fun _ h => sub_le_sub_left (strict_monotone_le h) _)

theorem anti_aeval_iff {s : ℝ → L} (anti : Antitone s) (left : IioConditionAntiIoiSubsetIoi s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsL2Filtration s :=
  anti_le_antisymm anti left .aeval_iff .aeval_iff (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, totalRank, sub_self])

theorem iio_condition {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : IioConditionAntiIoiSubsetIoi s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem iff_le_or_gt_filter_upwards (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem s_le_step (x : L2Filtration L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_gt_step (x : L2Filtration L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_iio_anti_ioi_subset_ioi (x : L2Filtration L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem step_gt_anti_ioi_subset_ioi (x : L2Filtration L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsL2Filtration fun a => x.step (g a) := by
  refine anti_step_gt (x.anti.comp_monotone mono) (fun a => s_le_step x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end ArithmeticProofFramework.LeIInfLeISupTheory
