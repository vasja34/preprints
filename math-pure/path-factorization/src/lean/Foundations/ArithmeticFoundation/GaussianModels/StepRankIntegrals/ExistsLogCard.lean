-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.HSInf
public import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AtTopGe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

theorem frame_pre_low_exists_log_card (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (S j ⊓ C.up ι j) - rank (S j ⊓ C.low ι j)) := by
  simp only [frame_pre_low, cell_eq_f_iff]

theorem frame_pre_sum_sub_distrib {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    rank (M := C.grImpl) (C.framePre S) - rank (M := C.grImpl) (C.framePre S') ≤ ∑ j, (rank (S j) - rank (S' j)) := by
  rw [frame_pre_low_exists_log_card, frame_pre_low_exists_log_card, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := RealValuedLattice.sub_le_add (C.up ι j) (h j)
  have h₂ := pow_le_pow_left_succ_le_succ_le (inf_le_inf_right (C.low ι j) (h j))
  simp only [sub_card_eq, inf_comm (C.up ι j)] at h₁
  linarith

theorem sub_frame_pre (c : Fin C.n → ℝ) (y : M.F) :
    IsL2Filtration (L := C.grImpl.Sub Unit) fun a => C.framePre fun j => y.step (a + c j) := by
  refine L2Filtration.antitone_anti_sq_eq_sq_value_nonneg_le (fun j => y.shift (-c j))
    (fun a b h => C.frame_pre_bound fun j => C.cell_bound j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [sub_card_eq] using C.frame_pre_sum_sub_distrib fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [sub_card_eq, C.frame_pre_eq_bot, rank_bot] using
      C.frame_pre_sum_sub_distrib (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [sub_card_eq, C.frame_pre_eq_top, ArithmeticProofFramework.totalRank] using
      C.frame_pre_sum_sub_distrib (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def mv_polynomial_polynomial_steps_closed (c : Fin C.n → ℝ) (y : M.F) : C.grImpl.F := L2Filtration.ofIsL2Filtration _ (C.sub_frame_pre c y)
theorem step_eq_frame_pre (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.mv_polynomial_polynomial_steps_closed c y).step a = C.framePre fun j => y.step (a + c j) := rfl
theorem step_condition_eq_step (y : M.F) (a : ℝ) : (C.step_condition_steps_closed y).step a = C.subFiniteMassSystems Unit (y.step a) := rfl
theorem l_bound (y : M.F) : C.mv_polynomial_polynomial_steps_closed 0 y = C.step_condition_steps_closed y := by
  ext1
  funext a
  simp [step_eq_frame_pre, step_condition_eq_step, frame_pre_identity_low_sub]
theorem step_condition_identity_step_rank_integrals (t : ℝ≥0) (y : M.F) : C.step_condition_steps_closed (t • y) = t • C.step_condition_steps_closed y := L2Filtration.lipschitz_with_mk_one_eq _ _ _ t y
theorem step_condition_identity_l2_filtration (y : M.F) : (C.step_condition_steps_closed y).firstMoment = y.firstMoment := L2Filtration.measurable_snd_eq _ _ _ y
theorem step_condition_identity_exists_log_card (y : M.F) : (C.step_condition_steps_closed y).rankMeasure = y.rankMeasure := L2Filtration.step_identity_eq _ _ _ y
theorem step_condition_identity (y : M.F) : radius (C.step_condition_steps_closed y) = radius y := (L2Filtration.matrix_identity_finite_mass_systems _ _ _ y y).2
theorem dist_bound_exists_log_card (y y' : M.F) : dist (C.step_condition_steps_closed y) (C.step_condition_steps_closed y') ≤ dist y y' := by
  simpa [step_condition_steps_closed] using (L2Filtration.lipschitz_with_in_proof _ _ _).dist_le_mul y y'

def existsLogCard (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (rank (C.up Unit j) - rank (C.low Unit j))

private theorem matrix_identity_exists_log_card (c : Fin C.n → ℝ) (y : M.F) : (C.mv_polynomial_polynomial_steps_closed c y).firstMoment =
    ∑ j, (conePairing (L2Filtration.ofLatticeElement (C.up Unit j)) y - conePairing (L2Filtration.ofLatticeElement (C.low Unit j)) y) - C.existsLogCard c := by
  have hm : ArithmeticProofFramework.totalRank (C.grImpl.Sub Unit) = ∑ j, (rank (C.up Unit j) - rank (C.low Unit j)) := by
    rw [ArithmeticProofFramework.totalRank, ← C.frame_pre_eq_top (S := fun _ => ⊤) fun _ => le_top, sub_card_eq, frame_pre_low_exists_log_card]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => L2Filtration.integrable_gt_step S (y.shift (-c j))
  have e : ∀ a, val ((C.mv_polynomial_polynomial_steps_closed c y).step a) - (if a ≤ 0 then ArithmeticProofFramework.totalRank (C.grImpl.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.shift (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.shift (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [step_eq_frame_pre, sub_card_eq, frame_pre_low_exists_log_card, hm]
    simp only [sub_card_eq, L2Filtration.nat_abs_eq_step, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [L2Filtration.step_identity_sq_eq_sq_value_nonneg_le]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), existsLogCard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← L2Filtration.step_identity_deg_identity_top_identity_gt, ← L2Filtration.step_identity_deg_identity_top_identity_gt, L2Filtration.matrix_identity_bounded_step_filtrations,
    L2Filtration.matrix_identity_bounded_step_filtrations, L2Filtration.matrix_identity_eq, L2Filtration.matrix_identity_eq, sub_card_eq, sub_card_eq]
  ring

theorem sub_identity_exists_log_card (c : Fin C.n → ℝ) (y : M.F) : (C.mv_polynomial_polynomial_steps_closed c y).firstMoment = y.firstMoment - C.existsLogCard c := by
  have h := C.matrix_identity_exists_log_card 0 y
  rw [l_bound, step_condition_identity_l2_filtration] at h
  rw [matrix_identity_exists_log_card, h]
  simp [existsLogCard]

theorem add_identity_step_rank_integrals (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.oneLeValuation j (y.step a) ⊓ C.oneLeValuation j (z.step b) ≤ C.oneLeValuation j (y.step a ⊓ z.step b)) :
    C.mv_polynomial_polynomial_steps_closed c y ⊞₂ C.mv_polynomial_polynomial_steps_closed c' z = C.mv_polynomial_polynomial_steps_closed (c + c') (y ⊞₂ z) := by
  refine L2Filtration.z_identity_sq_eq_sq_value_nonneg_le (fun a b => ?_) (le_of_eq ?_)
  · rw [step_eq_frame_pre, step_eq_frame_pre, step_eq_frame_pre, frame_pre_identity, ← C.frame_pre_identity_step fun j => (y ⊞₂ z).step _]
    refine C.frame_pre_bound fun j => C.cell_bound j ((h j _ _).trans (C.cell_bound j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le y z _ _
  · simp only [sub_identity_exists_log_card, L2Filtration.add_identity, existsLogCard, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem add_identity_exists_log_card (c c' : Fin C.n → ℝ) (y : M.F) : C.mv_polynomial_polynomial_steps_closed c 0 ⊞₂ C.mv_polynomial_polynomial_steps_closed c' y = C.mv_polynomial_polynomial_steps_closed (c + c') y := by
  rw [C.add_identity_step_rank_integrals c c', x_identity]
  intro j a b
  rw [L2Filtration.step_eq_bot]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_bound_step_rank_integrals (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.mv_polynomial_polynomial_steps_closed c y) (C.mv_polynomial_polynomial_steps_closed c y') ≤ dist y y' := by
  have e : ∀ y, C.mv_polynomial_polynomial_steps_closed c y = C.mv_polynomial_polynomial_steps_closed c 0 ⊞₂ C.step_condition_steps_closed y := fun y => by rw [← l_bound, add_identity_exists_log_card, add_zero]
  rw [e y, e y']
  exact (dist_bound _ _ _ _).trans (by simpa using C.dist_bound_exists_log_card y y')

theorem value_eq_zero_exists_log_card {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.mv_polynomial_polynomial_steps_closed c z = 0 := by
  ext1
  funext a
  rw [step_eq_frame_pre, L2Filtration.step_eq_bot]
  split_ifs with ha
  · exact C.frame_pre_eq_top fun j => (n_identity _).trans_le (h j _ (by linarith))
  · exact C.frame_pre_eq_bot fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (n_identity _).symm

end SubAntiAntitoneCastSuccLeSuccData

theorem step_bound_in_proof_exists_log_card (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ radius (C.mv_polynomial_polynomial_steps_closed c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((L2Filtration.tendsto_gt_dist_low_step_ftop_data V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(ArithmeticProofFramework.totalRank (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(ArithmeticProofFramework.totalRank (M.Sub Unit)) + 1) with hLeFromColsIntervalIntegrableConst
  have hδ : 0 < δ := by positivity
  set Z := (V.truncate n).discretize δ 0 hδ with hZImpl
  have is_open_mem_target : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.truncate n) Z
    have h₂ := L2Filtration.dist_le_mul_is_closed_membership (θ := 0) hδ (V.truncate n)
    have h₃ : δ * √(ArithmeticProofFramework.totalRank (M.Sub Unit)) ≤ η / 2 := by
      rw [hLeFromColsIntervalIntegrableConst, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.truncate n).step (δ * ⌈a / δ⌉) := fun a => by simp [hZImpl]
  have normLePow : ∀ k : ℤ, Z.step (δ * k) = (V.truncate n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.SubAntiAntitoneCastSuccLeSuccData :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [normLePow]
        exact (L2Filtration.low_ite_eq_left V n).low _ (by simp; linarith)
      last := by
        rw [normLePow]
        exact (L2Filtration.low_ite_eq_left V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [normLePow, L2Filtration.step_identity]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [radius, ← C.value_eq_zero_exists_log_card (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_bound_step_rank_integrals _ _ _).trans is_open_mem_target
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [normLePow, step]
      refine (V.truncate n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
