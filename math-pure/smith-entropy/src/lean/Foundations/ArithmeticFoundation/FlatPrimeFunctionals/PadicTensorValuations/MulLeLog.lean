-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PowLeLog

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

theorem value_nonneg_mul_le_log (Y : SamplePartition BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : 0 ≤ logUnivUniformDyadicSamples Y I j := Real.log_natCast_nonneg _

theorem factors_through_cm_field_properties_le {Y Y' : SamplePartition BinaryIndex} (h : Y ≤ Y') : logUnivUniformDyadicSamples Y' I j ≤ logUnivUniformDyadicSamples Y I j := by
  classical
  have hf : Function.FactorsThrough (UniformDyadicSample.lab Y' : UniformDyadicSample I j → _) (UniformDyadicSample.lab Y) := fun _ _ => UniformDyadicSample.lab_identity_uniform_dyadic_samples h
  refine log_bound_log_neg_mul_log (card_le_card_of_surjOn (Function.extend (UniformDyadicSample.lab Y) (UniformDyadicSample.lab Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_on_gt_ioi_mul_le_log {x : PartitionPath BinaryIndex} (hx : x.IsFiltrationOn I) (j : ℕ) :
    IntegrableOn (fun t => logUnivUniformDyadicSamples (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logUnivUniformDyadicSamples (x t) I j := fun _ _ h => factors_through_cm_field_properties_le (hx.mono h)
  have h1 : IntegrableOn (fun t => logUnivUniformDyadicSamples (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), log_univ_eq_zero]

theorem log_identity_statement_eq_proof_type (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    ioiLogUniv x I j = (∫ t in Set.Ioi (0 : ℝ), logUnivUniformDyadicSamples (x (t * (derivMemW j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logUnivUniformDyadicSamples (x t) I j) 0 (inv_pos.2 (value_pos_tag_condition j)), ioiLogUniv, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem mul_le_log_padic_tensor_valuations (hx : ∀ c, (s.x c).IsFiltrationOn I) {M : ℝ} (hM0Impl : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : moveCarrier s I E j n τ ≠ 0) : ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) ≤
      ∑ c, inlInrCard τ c * ioiLogUniv (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := value_pos_tag_condition j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * derivMemW j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => inlInrCard τ c * logUnivUniformDyadicSamples (s.x c (t * (derivMemW j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have hbiImpl (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logUnivUniformDyadicSamples (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrable_on_gt_ioi_mul_le_log (hx c) j)
    exact this.const_mul _
  have hb0Impl (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (value_nonneg_mul_le_log ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * derivMemW j then logEquivPermRangeChainData (moveCarrier s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => hbiImpl c)) ?_
    · split_ifs
      exacts [log_nonneg_pow_le_log .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (hb0Impl t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * derivMemW j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (log_bound_pow_le_log hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (factors_through_cm_field_properties_le ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (hb0Impl t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * derivMemW j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg hM0Impl hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, inlInrCard τ c * ioiLogUniv (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, log_identity_statement_eq_proof_type]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => hbiImpl c), integral_finsetSum _ fun c _ => hbiImpl c,
    hA, hB] at hle
  rw [ioiLog]
  nlinarith [mul_le_mul_of_nonneg_left (exp_bound_pow_le_log j) (mul_nonneg hM0Impl hκ)]

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
