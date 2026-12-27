-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem deg_identity_deg_identity_top_identity_gt {f : L → ℝ} {x : L2Filtration L}
    (h : Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0) :
    integratedDegree f x = ∫ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) h, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem integrable_gt_step_ioi_le_enn_real {f : L → ℝ} (h0 : f ⊥ = 0) {x : L2Filtration L} (hx : (range x.step).Finite) :
    Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, f ⊤ = c * val (⊤ : L) := by
    rcases eq_or_ne (⊤ : L) ⊥ with h | h
    · exact ⟨0, by rw [h, h0, zero_mul]⟩
    · exact ⟨_, (div_mul_cancel₀ _ fun e => h (CompleteRankLattice.a_eq_bot e.le)).symm⟩
  have h₁ := integrable_gt_step_dist_le_measure hx (fun S => f S - c * val S) (by simp [h0, CompleteRankLattice.val_bot]) (by simp [hc])
  refine (h₁.add ((integrable_gt_step ⊤ x).const_mul c)).congr (.of_forall fun a => ?_)
  simp only [Pi.add_apply, top_inf_eq, hc]
  split_ifs <;> ring

theorem deg_identity_pair_identity_le {f g : L → ℝ} (pairIdentity : f ⊥ = 0) (g0Impl : g ⊥ = 0) {x : L2Filtration L} (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a)) (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    integratedDegree f x ≤ integratedDegree g x := by
  rw [deg_identity_deg_identity_top_identity_gt (integrable_gt_step_ioi_le_enn_real pairIdentity hx), deg_identity_deg_identity_top_identity_gt (integrable_gt_step_ioi_le_enn_real g0Impl hx)]
  refine integral_mono (integrable_gt_step_ioi_le_enn_real pairIdentity hx) (integrable_gt_step_ioi_le_enn_real g0Impl hx) fun a => ?_
  dsimp only
  split_ifs with h
  exacts [neg a h, by simpa using pos a (not_le.1 h)]

theorem range_step_ioi_le_enn_real (S : L) : (range (ofLatticeElement S).step).Finite :=
  (toFinite {⊤, S, ⊥}).subset (range_subset_iff.2 fun a => by rw [step_eq_bot_comp_step]; split_ifs <;> simp)

theorem step_ioc_eq {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : integratedDegree f (ofLatticeElement S) = f S := by
  have e : (fun a => f ((ofLatticeElement S).step a) - if a ≤ 0 then f ⊤ else 0) = (Ioc (0 : ℝ) 1).indicator fun _ => f S := by
    funext a
    rw [step_eq_bot_comp_step]
    by_cases h₀ : a ≤ 0 <;> by_cases h₁ : a ≤ 1 <;> simp [indicator, h₀, h₁, h0, not_le.1, not_lt.2]
  rw [deg_identity_deg_identity_top_identity_gt (integrable_gt_step_ioi_le_enn_real h0 (range_step_ioi_le_enn_real S)), e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem step_eq_ioc_ioi_le_enn_real {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) {f : L → ℝ} (h0 : f ⊥ = 0) {a : ℝ} (ha : β 0 < a) :
    f (x.step a) = ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := by
  by_cases h : ∃ i : Fin n, a ∈ Ioc (β i.castSucc) (β i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hj' => ?_) _) (by simp), indicator_of_mem hi]
    · congr 1
      refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_))) (x.anti hi.2)
      exact Fin.castSucc_lt_iff_succ_le.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj))
    · have h₁ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj'.2))
      have h₂ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hj'.1.trans_le hi.2))
      exact hj (le_antisymm h₂ h₁)
  · have high : ∀ i, β i < a := fun i => by
      induction i using Fin.induction with
      | zero => exact ha
      | succ i ih => exact not_le.1 fun hi => h ⟨i, ih, hi⟩
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _, hx a, ← h0]
    congr 1
    exact le_bot_iff.1 (iSup₂_le fun i hi => absurd hi (high i).not_ge)

theorem succ_identity_ioi_le_enn_real {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β) (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite) {f : L → ℝ}
    (h0 : f ⊥ = 0) :
    integratedDegree f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have int : ∀ (u v c : ℝ), Integrable ((Ioc u v).indicator fun _ => c) := fun u v c =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have e : ∀ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) =
      ((Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a) +
      ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := fun a => by
    rcases le_or_gt a (β 0) with h | h
    · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => (hi.1.trans_le h).not_ge (hβ.monotone (Fin.zero_le _))) _, top_le_iff.1 (top.ge.trans (x.anti h))]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, not_le.1, not_lt.2]
    · rw [← step_eq_ioc_ioi_le_enn_real hβ hx h0 h]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, h.not_ge, sub_eq_neg_add]
  rw [deg_identity_deg_identity_top_identity_gt (integrable_gt_step_ioi_le_enn_real h0 fin)]
  simp only [e]
  have is_integral_iff : Integrable fun a => (Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a :=
    (int _ _ _).sub (int _ _ _)
  rw [integral_add is_integral_iff (integrable_finsetSum _ fun i _ => int _ _ _),
    integral_sub (int _ _ _) (int _ _ _), integral_finsetSum _ fun i _ => int _ _ _]
  simp only [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  congr 1
  · rw [Real.volume_real_Ioc, Real.volume_real_Ioc, ← sub_mul, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_real_Ioc_of_le (hβ i.castSucc_lt_succ).le]

private theorem e_nn_real_bound_ioi_le_enn_real (x : L2Filtration L) {f : ℝ → ℝ} (hf : ∀ a, f a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂x.rankMeasure ≤ ENNReal.ofReal (radius x ^ 2) := by
  rw [pow_eq_integral, ofReal_integral_eq_lintegral_ofReal (mem_lp_in_proof x).integrable_sq (.of_forall fun a => sq_nonneg a)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hf a)

private theorem le_length_append_of_length_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, g t = μ.real (s t)) : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * g t) ≤
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le (by simp))
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

theorem ioi_le_enn_real (x : L2Filtration L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (e_nn_real_bound_ioi_le_enn_real x (f := fun a => max a 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      (by fun_prop) two_pos]
    refine le_length_append_of_length_eq_zero fun t ht => ?_
    rw [← rank_measure_ici_eq_val_step]
    congr 1
    ext a
    simp [ht.not_ge]
  · rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]

theorem ioi_le_enn_real_tendsto_gt_at_top (x : L2Filtration L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (e_nn_real_bound_ioi_le_enn_real x (f := fun a => max (-a) 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) (by fun_prop) two_pos]
    refine le_length_append_of_length_eq_zero fun t ht => ?_
    rw [← real_eq_step_mem_lp_gt_measure]
    congr 1
    ext a
    simp [ht.le.not_gt, lt_neg]
  · rcases le_total a 0 with h | h <;> simp [h]

end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
