-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.L2Filtration
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.ComapAlgebraMap
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice CompleteRankLattice
variable {L : Type*} [CompleteRankLattice L]

theorem antitone_gt_step (S : L) (x : L2Filtration L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => strict_monotone_le (inf_le_inf_left S (x.anti h))

theorem step_strict_bound_slice (x : L2Filtration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have ballContinuousAt := is_glb_gt dir
  rw [iInf_subtype'', ← x.left] at ballContinuousAt
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem continuous_within_at_gt_step (S : L) (x : L2Filtration L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (antitone_gt_step S x hb)
  · obtain ⟨c, hc, lt⟩ := step_strict_bound_slice x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [antitone_gt_step S x hb, sub_le_add S (x.anti hc.le)]

theorem tendsto_gt_step_l2_filtrations (S : L) (x : L2Filtration L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendsto_gt_at_top_measured_systems x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => padic_val_rat_nonneg _) (fun _ => strict_monotone_le inf_le_right) lim

theorem tendsto_gt_step_slice (S : L) (x : L2Filtration L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendsto_gt_at_top_congr (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => strict_monotone_le inf_le_left
  have := sub_le_add S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem is_finite_measure_eq_step (x : L2Filtration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine is_finite_measure_identity (M := totalRank L) (fun a b hab => ?_)
    (fun a => (continuous_within_at_gt_step S x a).sub (continuous_within_at_gt_step T x a))
    (by simpa using (tendsto_gt_step_l2_filtrations S x).sub (tendsto_gt_step_l2_filtrations T x)) fun a => ?_
  · have mod := val_sup_add_val_inf (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      strict_monotone_le (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [le_top_ord_nonneg_le (S ⊓ x.step a), padic_val_rat_nonneg (T ⊓ x.step a)]

def slice (x : L2Filtration L) (S : L) : Measure ℝ := (is_finite_measure_eq_step x (bot_le : ⊥ ≤ S)).choose

instance (x : L2Filtration L) (S : L) : IsFiniteMeasure (slice x S) := (is_finite_measure_eq_step x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_eq_step (x : L2Filtration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (is_finite_measure_eq_step x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem slice_bound (x : L2Filtration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := is_finite_measure_eq_step x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, slice_eq_step, slice_eq_step, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem slice_eq_enn_real (x : L2Filtration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), slice_eq_step] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendsto_gt_step_slice S x))

theorem univ_eq_enn_real (x y : L2Filtration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := ici_bound (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => slice_bound x le_top) (fun b c h => slice_bound x (y.anti h))
    (fun t ht => by
      simp only [slice_eq_enn_real] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_gt_step_slice ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [slice_eq_enn_real] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_gt_step_l2_filtrations ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [slice_eq_step, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((continuous_within_at_gt_step (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end ArithmeticProofFramework.IntegrableSqMeasureTheory
