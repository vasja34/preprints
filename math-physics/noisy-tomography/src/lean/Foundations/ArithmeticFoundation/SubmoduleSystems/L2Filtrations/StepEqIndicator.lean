-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MulMemOfReal

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem real_eq_step_step_eq_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : L2Filtration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [CompleteRankLattice.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', CompleteRankLattice.inf_le_inf_left_rel_bound_eq anti.directed_le]
  exact real_identity_l2_filtrations (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem ici_eq_u {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem measure_eq_step_step_eq_indicator (x y : L2Filtration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointRankMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (jointRankMeasure x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← real_eq_step_step_eq_indicator (μ := jointRankMeasure x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [joint_rank_measure_ici_prod_ici, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, ici_eq_u hU]
  rw [← real_eq_step_step_eq_indicator y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, ici_eq_u hV]

theorem measure_identity_step_eq_indicator (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x y : L2Filtration L) :
    jointRankMeasure (comp φ hφ x) (comp ψ hψ y) = (jointRankMeasure x y).map fun p => (φ p.1, ψ p.2) :=
  measure_identity _ _ fun a b => by
    have measurableGtENNReal : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply measurableGtENNReal (measurableSet_Ici.prod measurableSet_Ici), comp_step, comp_step,
      ← measure_eq_step_step_eq_indicator x y (U := {u | a ≤ φ u}) (V := {v | b ≤ ψ v}) (fun _ _ l h => le_trans h (hφ.mono l)) fun _ _ l h => le_trans h (hψ.mono l)]
    rfl

theorem measure_identity_l2_filtrations (x : L2Filtration L) : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) :=
  measure_identity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← rank_measure_ici_eq_val_step,
      ← Ici_inter_Ici]
    rfl

theorem ici_eq_step_step_eq_indicator (x : L2Filtration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem mul_gt_step_eq_indicator (t : ℝ≥0) : PrimesPminLogPminData fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  rank_le_pow := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem eval_iff_eq_mul_gt (t : ℝ≥0) (x : L2Filtration L) : dilate t x = comp _ (mul_gt_step_eq_indicator t) x := by
  ext a
  rw [comp_step]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [z_mod_eq_cone, ite_eq_left rfl, const_eq_bot]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [eval_iff_eq_step ht, ← ici_eq_step_step_eq_indicator]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem measure_identity_l2_filtration (s t : ℝ≥0) (x y : L2Filtration L) :
    jointRankMeasure (dilate s x) (dilate t y) = (jointRankMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [eval_iff_eq_mul_gt, eval_iff_eq_mul_gt, measure_identity_step_eq_indicator]

theorem monotone_id_step_eq_indicator : PrimesPminLogPminData id := ⟨monotone_id, 1, fun a => by simp⟩

theorem monotone_id_eq_x (x : L2Filtration L) : comp id monotone_id_step_eq_indicator x = x := L2Filtration.ext (funext fun a => ici_eq_step_step_eq_indicator x a)

theorem indicator_in_proof_step_eq_indicator {U : Set ℝ} (hU : IsUpperSet U) : PrimesPminLogPminData (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  rank_le_pow := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem step_eq_indicator (x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    ofLatticeElement (⨆ b ∈ U, x.step b) = comp _ (indicator_in_proof_step_eq_indicator hU) x := by
  ext a
  rw [comp_step]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [step_eq_top _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [step_eq_s _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [step_eq_bot_l2_filtrations _ h₁, none]

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
