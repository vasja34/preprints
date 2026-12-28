-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem map_measure_real_apply_measurable_id_gt {x y : L2Filtration L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) : jointRankMeasure x y = x.rankMeasure.map fun s => (s, φ s) := by
  refine measure_identity x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← rank_measure_ici_eq_val_step]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, CompleteRankLattice.val_bot, ← measureReal_empty (μ := x.rankMeasure)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← rank_measure_ici_eq_val_step]
    congr 1
    ext s
    simp [hs]

def normLePow (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_in_proof_norm_le_pow (A δ : ℝ) : Measurable (normLePow A δ) := by unfold normLePow; fun_prop

theorem inl_bound_identity_norm_le_pow (x : L2Filtration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    jointRankMeasure x ((x.discretize δ 0 hδ).truncate A) = x.rankMeasure.map fun s => (s, normLePow A δ s) := by
  refine map_measure_real_apply_measurable_id_gt (measurable_in_proof_norm_le_pow A δ) fun b => ?_
  rw [step_identity]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [normLePow, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)

theorem sub_le_max_norm_le_pow {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) : |s - normLePow A δ s| ≤ δ + max (|s| - A) 0 := by
  have h₁ : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂ : s < δ * (⌊s / δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [normLePow, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem tendsto_gt_at_top_norm_le_pow {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - normLePow n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have is_open_mem_target : ∀ (n : ℕ) s, |s - normLePow n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 := fun n s =>
    sub_le_max_norm_le_pow n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs : MemLp (fun s : ℝ => |s|) 2 μ := hμ.abs
  have bound : MemLp (fun s : ℝ => 1 + |s|) 2 μ := (memLp_const (1 : ℝ)).add habs
  have measurableGtENNReal : ∀ n : ℕ, Measurable fun s => (s - normLePow n (1 / (n + 1)) s) ^ 2 := fun n =>
    (measurable_id'.fun_sub (measurable_in_proof_norm_le_pow n (1 / (n + 1)))).pow_const 2
  have dom : ∀ (n : ℕ) s, ‖(s - normLePow n (1 / (n + 1)) s) ^ 2‖ ≤ (1 + |s|) ^ 2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((is_open_mem_target n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point : ∀ s, Tendsto (fun n : ℕ => s - normLePow n (1 / (n + 1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := is_open_mem_target n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (measurableGtENNReal n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim

theorem inl_bound_eq_integral (x : L2Filtration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    l2Dist x ((x.discretize δ 0 hδ).truncate A) ^ 2 = ∫ s, (s - normLePow A δ s) ^ 2 ∂x.rankMeasure := by
  rw [pow_eq_measure, inl_bound_identity_norm_le_pow, integral_map (measurable_id'.prodMk (measurable_in_proof_norm_le_pow _ _)).aemeasurable
    (by fun_prop)]

theorem range_inl_bound_norm_le_pow (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.discretize δ 0 hδ).truncate A).step).Finite := by
  refine (((finite_Icc ⌈(-A - 0) / δ⌉ ⌈(A - 0) / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_identity]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem range_strict_bound_norm_le_pow (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : L2Filtration L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ l2Dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_gt_at_top_norm_le_pow (mem_lp_in_proof x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← inl_bound_eq_integral x n (by positivity)] at hn
  refine ⟨_, range_inl_bound_norm_le_pow x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [step_identity]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

end ArithmeticProofFramework.IntegrableSqMeasureTheory
