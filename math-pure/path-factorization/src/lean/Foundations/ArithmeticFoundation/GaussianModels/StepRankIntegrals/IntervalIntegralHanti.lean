-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixUnfold

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

theorem integral_le_mul_interval_integral_hanti {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (g0Impl : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => g0Impl a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def subSubUZero (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  isUnitGtElim (intMatrixCast K v) fun i => (y i).step (a - β i)

theorem step_identity_bot_lt_step (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    stepCard v y β a = FiniteMassSubmoduleSystem.rank (subSubUZero v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [stepCard, submodule_system_identity_gaussian_real_sub, subSubUZero]

theorem antitone_in_proof_inr_bound_bound (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (subSubUZero v y β) :=
  fun _ _ h => i_sup_mono_le _ fun i => (y i).anti (sub_le_sub_right h _)

theorem step_bound_in_proof_interval_integral_hanti (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).columnImage (fun j => (v j i : K)) ≤ subSubUZero v y β a :=
  scalar_column_image_bound_support_le_card (intMatrixCast K v) (fun i => (y i).step (a - β i)) i

theorem exp_le_pow [DecidableEq ρ] (hm : M.mass = 1) {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) {y : κ → M.F}
    {β sh : κ → ℝ} (hsh : ∀ β', jd v y β + ∑ i, sh i * (β' i - β i) ≤ jd v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (g0Impl : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).columnImage (fun j => (v j k : K)) ≤ subSubUZero v y β a)
    (h₂ : ∀ a, c < a → FiniteMassSubmoduleSystem.rank (M := M) (subSubUZero v y β a ⊔ ((y k).step (a - δ - β k)).columnImage fun j => (v j k : K)) -
      FiniteMassSubmoduleSystem.rank (subSubUZero v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, subSubUZero v y β' a ≤ subSubUZero v y β a ⊔ ((y k).step (a - δ - β k)).columnImage fun j => (v j k : K) :=
    fun a => atom_bound fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (step_bound_in_proof_interval_integral_hanti v y β a i).trans le_sup_left
  have hint := integrable_in_proof_integral_congr_ae_of_forall_eq hm hvImpl y
  have key := integral_le_mul_interval_integral_hanti ((hint β').sub (hint β)) hg g0Impl hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := hsh β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, jd, jd] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, step_identity_bot_lt_step]
    linarith
  · have := FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, step_identity_bot_lt_step]
    linarith

structure MatrixSubStepIntervalIntegralData [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = isUnitGtElim 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ columnImage (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def elimIntervalIntegralHanti (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def rootInProof (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrix_from_cols_from_cols_interval_integrable_const [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    GaussianRealCondition (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem matrix_identity_interval_integral_hanti [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace MatrixSubStepIntervalIntegralData
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : MatrixSubStepIntervalIntegralData y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hValuePosLimConstAddLe : 0 < ϑ)
include h

theorem add_le_pow_interval_integral_hanti (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.add_le_pow_interval_integral_hanti ⟨k, hk⟩)

theorem scalar_column_image_le_add (i : Fin n) : columnImage (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem elim_eq_card_is_disjoint_from_centers (hm : M.mass = 1) :
    ∑ k, Sum.elim (fun j => FiniteMassSubmoduleSystem.rank ((y j).step (b j)))
      (fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)),
    Finset.sum_range_sub (fun i => FiniteMassSubmoduleSystem.rank (S i)), h.zero, h.last, matrix_unfold, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm]
  ring

include hξ hValuePosLimConstAddLe

theorem matrix_bound_interval_integral_hanti {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ subSubUZero (Matrix.fromCols 1 v) (elimIntervalIntegralHanti n y ξ) (rootInProof n b ξ ϑ) a := by
  have hAevalIffEval : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine atom_bound fun j => le_trans ?_ (step_bound_in_proof_interval_integral_hanti _ _ _ a (.inl j))
    rw [matrix_identity_interval_integral_hanti]
    refine scalar_column_image_inclusion _ ?_
    simp only [elimIntervalIntegralHanti, rootInProof, Sum.elim_inl, L2Filtration.step_bound_in_proof hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ hAevalIffEval]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (step_bound_in_proof_interval_integral_hanti _ _ _ a (.inr ⟨k, hk⟩)))
    refine scalar_column_image_inclusion _ ?_
    simp only [elimIntervalIntegralHanti, rootInProof, Sum.elim_inr, L2Filtration.step_eq_bot]
    rw [ite_eq_left (by linarith)]

variable (hm : M.mass = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hsh : ∀ β', jd (Matrix.fromCols 1 v) (elimIntervalIntegralHanti n y ξ) (rootInProof n b ξ ϑ) + ∑ i, sh i * (β' i - rootInProof n b ξ ϑ i) ≤
    jd (Matrix.fromCols 1 v) (elimIntervalIntegralHanti n y ξ) β')
include hm hsh

theorem inr_le_add (i : Fin n) : sh (.inr i) ≤ FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) := by
  have hC : 0 ≤ FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) := sub_nonneg.2 (FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (h.add_le_pow_interval_integral_hanti i))
  set C := FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) with hCdef
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' haaImpl => by
    by_cases h' : a' ≤ c
    · simp [h', haaImpl.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := exp_le_pow hm (matrix_from_cols_from_cols_interval_integrable_const v) hsh (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) hValuePosLimConstAddLe (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (scalar_column_image_inclusion _ le_top).trans ((h.scalar_column_image_le_add i).trans (h.matrix_bound_interval_integral_hanti hξ hValuePosLimConstAddLe i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [elimIntervalIntegralHanti, Sum.elim_inr, L2Filtration.step_eq_bot, show rootInProof n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (sub_bound_matrix_unfold (h.matrix_bound_interval_integral_hanti hξ hValuePosLimConstAddLe i.2.le (by linarith)) _).trans ?_
      rw [hCdef, h.succ i]
      exact le_rfl
    · rw [columnImage, SubmoduleSystem.Sub.sub_eq_bot_submodule_system, sup_bot_eq, sub_self]

theorem inl_le_step (j : ρ) : sh (.inl j) ≤ FiniteMassSubmoduleSystem.rank ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have hAevalIffEval : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (elimIntervalIntegralHanti n y ξ (.inl j)).step (a - rootInProof n b ξ ϑ (.inl j)) :=
    fun _ _ haaImpl => (elimIntervalIntegralHanti n y ξ (.inl j)).anti (sub_le_sub_right haaImpl _)
  have key := exp_le_pow hm (matrix_from_cols_from_cols_interval_integrable_const v) hsh (.inl j)
    (g := fun a => FiniteMassSubmoduleSystem.rank ((elimIntervalIntegralHanti n y ξ (.inl j)).step (a - rootInProof n b ξ ϑ (.inl j))))
    (fun _ _ haaImpl => FiniteMassSubmoduleSystem.pow_le_pow_left_succ_le_succ_le (hanti haaImpl)) (fun _ => FiniteMassSubmoduleSystem.subspace_rank_nonneg _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.matrix_bound_interval_integral_hanti hξ hValuePosLimConstAddLe le_rfl ha))
    fun a _ => scalar_column_image_le_sub _ (hanti (sub_le_self a zero_le_one)) (step_bound_in_proof_interval_integral_hanti _ _ _ a _)
  simp only [elimIntervalIntegralHanti, rootInProof, Sum.elim_inl, L2Filtration.step_bound_in_proof hξ] at key
  convert key using 3
  field_simp
  ring
end MatrixSubStepIntervalIntegralData

theorem tendsto_gt_step_interval_integral_hanti (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FiniteMassSubmoduleSystem.rank (y.step (b - c / Real.exp t))) atTop (𝓝 (FiniteMassSubmoduleSystem.rank (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ CompleteRankLattice.tendsto_gt_at_top_measured_systems hanti

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
