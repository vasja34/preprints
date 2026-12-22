-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L]

structure BotTopRankBoundLiminfData (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  rankBoundSupportLeUniv : @LowerSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _ ε

def supportLeUniv (ε : L → ℝ≥0∞) (x : L2Filtration L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem integral_eq_ioc_support_le_univ {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem integral_bound_support_le_univ {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have normLePow : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [integral_eq_ioc_support_le_univ hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have measurableGtENNReal : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (measurableGtENNReal k).aemeasurable, integral_eq_ioc_support_le_univ hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have integralIdentity : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (integralIdentity ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum measurableGtENNReal).aemeasurable
  rw [setLAverage_eq, mean, integralIdentity, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (normLePow θ).trans_le hθ⟩

namespace BotTopRankBoundLiminfData
variable (h : BotTopRankBoundLiminfData ε)
include h

theorem liminf_bound {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => RealValuedLattice.rankDistance (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.rankBoundSupportLeUniv T c hc)).mono fun _ => le_of_lt)

theorem measurable_gt_step_support_le_univ (x : L2Filtration L) : Measurable fun a => ε (x.step a) := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => strict_monotone_le (x.anti e)
  refine h.rankBoundSupportLeUniv.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono ?_))
  intro a ha cont
  apply ha
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = RealValuedLattice.rankDistance _ _
  rcases le_total a b with e | e
  · rw [RealValuedLattice.rank_distance_of_le (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [RealValuedLattice.sup_comm_inf_comm_eq, RealValuedLattice.rank_distance_of_le (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem lower_semicontinuous_in_proof_support_le_univ : LowerSemicontinuous (supportLeUniv ε : L2Filtration L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := strict_mono_gt_step lim
  calc supportLeUniv ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.liminf_bound ha)
    _ ≤ liminf (fun n => supportLeUniv ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable_gt_step_support_le_univ _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem lintegral_mono_step_identity_le (A : ℝ≥0) (x : L2Filtration L) : supportLeUniv ε (truncate A x) ≤ supportLeUniv ε x := lintegral_mono fun a => by
  simp only [step_identity]
  split_ifs <;> simp [h.bot, h.top]

theorem exists_is_algebraic_eval (x : L2Filtration L) {η : ℝ} (hη : 0 < η) :
    ∃ y : L2Filtration L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ supportLeUniv ε y ≤ supportLeUniv ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_gt_dist_low_step_ftop_data x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(totalRank L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(totalRank L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := integral_bound_support_le_univ (h.measurable_gt_step_support_le_univ x) hδ
  refine ⟨(x.discretize _ θ hδ).truncate n, range_inl_bound x θ hδ n, fun a => ?_, ?_, (h.lintegral_mono_step_identity_le _ _).trans hθ⟩
  · rw [step_identity]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.truncate n) ((x.discretize _ θ hδ).truncate n)
  have h₂ := (lipschitz_with_gt_lam (L := L) n).dist_le_mul x (x.discretize _ θ hδ)
  have h₃ := dist_le_mul_is_closed_membership (θ := θ) hδ x
  have h₄ : η / 2 / (√(totalRank L) + 1) * √(totalRank L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end BotTopRankBoundLiminfData
end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
