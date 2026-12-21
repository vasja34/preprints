-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top_one_le_valuation (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_eq_bot_one_le_valuation (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem ioi_eq_step (hz : IsIntegerStepWithin z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem sub_eq_step (hz : IsIntegerStepWithin z R) (m : ℤ) : z.rankMeasure {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      L2Filtration.rank_measure_ici_eq_val_step, L2Filtration.rank_measure_ici_eq_val_step, step, sub_self]

variable (h : L2Filtration.IsOpposite z z') (hz : IsIntegerStepWithin z R)
include h hz

theorem is_compl_step (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  ioi_eq_step hz a ▸ h.symm.is_compl_mem_ioi a

theorem ceil_int_cast_anti : IsIntegerStepWithin z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FiniteMassSubmoduleSystem.add_identity_sub_is_compl (is_compl_step h hz a)
    have h₂ := FiniteMassSubmoduleSystem.add_identity_sub_is_compl (is_compl_step h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (RealValuedLattice.a_eq_b_directed_partial_sups (z'.anti (Int.le_ceil a)) (by rw [FiniteMassSubmoduleSystem.sub_card_eq, FiniteMassSubmoduleSystem.sub_card_eq]; linarith)).symm
  · have := is_compl_step h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_eq_bot_one_le_valuation hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := is_compl_step h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_eq_top_one_le_valuation hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem is_compl_step_one_le_valuation (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := is_compl_step h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure SubalgebraEndTopIntIdemData (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  top_in_proof : L2Filtration.IsOpposite z z'
  int : IsIntegerStepWithin z R
  idem : ∀ m, e m * e m = e m
  evalDistinct : ∀ m : ℤ, subRealValuedLattice (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, subRealValuedLattice (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_idem_eval_distinct : ∃ e, SubalgebraEndTopIntIdemData z z' R e := by
  choose e idem evalDistinct ker using fun m => mul_eq_sub (is_compl_step_one_le_valuation h hz m)
  exact ⟨e, h, hz, idem, evalDistinct, ker⟩

omit h hz
def oneLeValuation (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) (m : ℤ) : M.toSubmoduleSystem.subalgebraEnd := e m - e (m + 1)

namespace SubalgebraEndTopIntIdemData
variable {e : ℤ → M.toSubmoduleSystem.subalgebraEnd} (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem mul_eq_sub_one_le_valuation (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem top_eq_step (m : ℤ) : subRealValuedLattice (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem mul_identity_saturated_families {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (sub_iff_mul (c.idem l)).1 (by rw [c.evalDistinct, c.evalDistinct]; exact z.anti (Int.cast_le.2 hl))

theorem mul_identity_one_le_valuation_saturated_families {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (sub_iff_mul (f := 1 - e l) (c.mul_eq_sub_one_le_valuation m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem a_eq_zero {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  sub_iff_exists_lim_sig.1 ((c.evalDistinct m).trans (step_eq_bot_one_le_valuation c.int hm))

theorem c_eq_one {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (sub_iff_exists_lim_sig.1 ((c.ker m).trans (step_eq_bot_one_le_valuation (ceil_int_cast_anti c.top_in_proof c.int) (by omega))))).symm

theorem mul_identity_omega {l m : ℤ} (hl : l ≤ m) : e l * oneLeValuation e m = oneLeValuation e m := by
  rw [oneLeValuation, mul_sub, c.mul_identity_saturated_families hl, c.mul_identity_saturated_families (by omega)]

theorem mul_eq_zero_saturated_families {l m : ℤ} (hl : m < l) : e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation, mul_sub, c.mul_identity_one_le_valuation_saturated_families hl.le, c.mul_identity_one_le_valuation_saturated_families (by omega), sub_self]

theorem mul_identity_one_le_valuation_one_le_valuation {l m : ℤ} (hl : l ≤ m) : oneLeValuation e m * e l = oneLeValuation e m := by
  rw [oneLeValuation, sub_mul, c.mul_identity_one_le_valuation_saturated_families hl, c.mul_identity_one_le_valuation_saturated_families (by omega)]

theorem mul_eq_zero_one_le_valuation_saturated_families {l m : ℤ} (hl : m < l) : oneLeValuation e m * e l = 0 := by
  rw [oneLeValuation, sub_mul, c.mul_identity_saturated_families hl.le, c.mul_identity_saturated_families (by omega), sub_self]

theorem mul_identity_one_le_valuation (m : ℤ) : oneLeValuation e m * oneLeValuation e m = oneLeValuation e m := by
  rw [oneLeValuation.eq_1 e m, sub_mul, ← oneLeValuation, c.mul_identity_omega le_rfl, c.mul_eq_zero_saturated_families (by omega), sub_zero]

theorem mul_eq_zero_one_le_valuation {l m : ℤ} (hl : l ≠ m) : oneLeValuation e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mul_identity_omega hl.le, c.mul_identity_omega (by omega), sub_self]
  · rw [c.mul_eq_zero_saturated_families hl, c.mul_eq_zero_saturated_families (by omega), sub_self]

theorem icc_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, oneLeValuation e m = 1 := by
  have addLeMultiplicative : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, oneLeValuation e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.c_eq_one (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, oneLeValuation]
      abel
  rw [addLeMultiplicative R (by omega), c.a_eq_zero (by omega), sub_zero]

theorem top_eq_step_one_le_valuation (m : ℤ) : subRealValuedLattice (oneLeValuation e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have submodule_src_gt : e m * (1 - e (m + 1)) = oneLeValuation e m := by rw [mul_sub, mul_one, c.mul_identity_saturated_families (by omega), oneLeValuation]
  rw [← c.evalDistinct, ← c.top_eq_step, sub_identity_saturated_families (c.idem m) (c.mul_eq_sub_one_le_valuation _), submodule_src_gt]
  rw [submodule_src_gt, sub_mul, one_mul, c.mul_identity_one_le_valuation_saturated_families (by omega), oneLeValuation]

theorem sub_bound_one_le_valuation {f : M.toSubmoduleSystem.subalgebraEnd} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → oneLeValuation e i * f = 0) :
    subRealValuedLattice f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (subRealValuedLattice (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.icc_eq_one, Finset.sum_mul]
  refine sum_le_b fun i _ => ?_
  by_cases hi : p i
  · exact (sub_bound_exists_lim_sig _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, bot_identity]
    exact bot_le

theorem step_eq_sub_saturated_families (m : ℤ) : z.step m = ⨆ i ≥ m, (subRealValuedLattice (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.evalDistinct]
    exact c.sub_bound_one_le_valuation fun i hi => c.mul_eq_zero_one_le_valuation_saturated_families (not_le.1 hi)
  · rw [c.top_eq_step_one_le_valuation]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem step_eq_sub_one_le_valuation (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (subRealValuedLattice (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.top_eq_step]
    exact c.sub_bound_one_le_valuation fun i hi => by rw [mul_sub, mul_one, c.mul_identity_one_le_valuation_one_le_valuation (by omega), sub_self]
  · rw [c.top_eq_step_one_le_valuation]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem iff_top_sub_iff (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subRealValuedLattice (e m) ≤ S := by
  simp only [c.top_in_proof.s_eq_step_shift_is_compl, sub_iff_kill_scalar (c.idem _), c.evalDistinct, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (sub_eq_step c.int m).1
    have mulMemOfReal := (sub_eq_step (ceil_int_cast_anti c.top_in_proof c.int) (1 - m)).2
    rwa [(sub_eq_step c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, mulMemOfReal] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem s_eq_step_shift_is_compl (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subRealValuedLattice (oneLeValuation e m) ≤ S := by
  rw [c.iff_top_sub_iff]
  refine ⟨fun hS m => (s_bound_sub_is_compl _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.icc_eq_one, Finset.mul_sum]
  refine sum_le_b fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mul_identity_omega hi]
    exact hS i
  · rw [c.mul_eq_zero_saturated_families hi, bot_identity]
    exact bot_le
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
