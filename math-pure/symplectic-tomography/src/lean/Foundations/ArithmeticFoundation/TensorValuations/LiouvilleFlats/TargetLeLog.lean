-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ExistsTopGt
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DistLeTarget
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.LatticeDistanceBounds
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DepthCondition
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ValuationLtOne

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem log_bound_decidable_eq {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (labelledTensor T y') ≤ F.val (labelledTensor T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.log_bound_label_space_geometry T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem log_bound_tensor_valuation {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : TensorValuation P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (labelledTensor T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := log_bound_decidable_eq F T (fun _ => z) y
  rw [F.const T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem card_identity_target_le_log (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem log_gt_target_le_log {P : Type} (F : TensorValuation P) (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : WeierstrassCurveSubmodule → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : WeierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * sum_mem_submodule_fin_inf L k τ M x) ≠ 0) :
    F.val (labelledTensor (fun x : WeierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * sum_mem_submodule_fin_inf L k τ M x) y) ≤
      #M * F.val (labelledTensor (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (WeierstrassCurveSubmodule → {i // i ∉ M} → Q) → ℚ := fun u => sum_mem_submodule_fin_inf L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : IsRationalTensorRestriction (fun x : WeierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * sum_mem_submodule_fin_inf L k τ M x)
      (tensorKroneckerProduct (integralInProof (X := fun (_ : M) (_ : WeierstrassCurveSubmodule) => Q) fun _ => L 0) R) :=
    IsRationalTensorRestriction.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, alg_eq L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.finrank_bound hres y).trans ((F.mul_le_max _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.integral_in_proof _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (log_bound_tensor_valuation F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [card_identity_target_le_log, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [WeierstrassCurveSubmodule, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem log_bound_target_le_log {P : Type} (F : TensorValuation P) (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : WeierstrassCurveSubmodule → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (labelledTensor (expIntegral L k τ) y) ≤ μ * (F.val (labelledTensor (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have ht0Impl : 0 ≤ t := (F.value_nonneg_comap_submodule ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.sum_bound_comap_submodule y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : expIntegral L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : WeierstrassCurveSubmodule → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * sum_mem_submodule_fin_inf L k τ M x := funext fun x => by
    rw [powerset_card_identity L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : expIntegral L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.value_nonneg_comap_submodule ..
    have hvImpl := F.value_nonneg_labelled_tensor (labelledTensor (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.infinite_place_le_log_height _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := log_gt_target_le_log F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (log_bound_decidable_eq F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem log_bound_icc_max_data {P : Type} (G : IccMaxData P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ)
    (τ : GeneratorsCondition g k) (μ : LamDenseIsDenseLamData g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : LamDenseIsDenseLamData g → P) (Φ : MeasureProdCondition g → P)
    (c : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → P) (y : MvPolynomialMatrix g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (labelledTensor (L 0) (c s)) ≤ σ)
    (sumEqZeroTargetLeLog : ∀ s l, G.d (z s) (Φ (succCastSucc s l)) ≤ 1 / g)
    (hdiagTargetLeLog : ∑ s, ∑ l, G.d (G.a_mem_intermediate_field (z s) (c s l) (1 / g)) (Φ (succCastSucc s l)) ≤ ε * g)
    (hend : ∀ e, G.d (Φ (lastInProof e)) (y e) ≤ ε) :
    G.val (labelledTensor (elimEqMatrix L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (labelledTensor (L 0) fun l => G.a_mem_intermediate_field (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.eval_le_pow (L 0) (fun _ => z s) (c s) _ hr fun l => G.hIccEqMul (z s) (c s l) _ hr
    rw [G.const (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have hPolynomialBound : ∀ s, G.val (labelledTensor (expIntegral L k fun c => τ s c) (Φ ∘ succCastSucc s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.a_mem_intermediate_field (z s) (c s l) (1 / g)) (Φ (succCastSucc s l)) := fun s => by
    have h := log_bound_target_le_log G.toTensorValuation L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ succCastSucc s)
      (fun l => G.a_mem_intermediate_field (z s) (c s l) (1 / g)) (sumEqZeroTargetLeLog s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.value_nonneg_comap_submodule (G.a_mem_intermediate_field (z s) (c s l) (1 / g)) (Φ (succCastSucc s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have hSumLeSumIdentityTargetLeLog := (polynomial_bound_exists_top_gt G.toTensorValuation _ Φ).trans (sum_le_sum fun s _ => hPolynomialBound s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at hSumLeSumIdentityTargetLeLog
  have shrinkInProof : ∑ e, G.d (Φ (lastInProof e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => hend e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have homogeneousComponentMemMove := log_bound_decidable_eq G.toTensorValuation (elimEqMatrix L τ) (Φ ∘ lastInProof) y
  rw [card_identity_target_le_log, Fintype.card_fin] at homogeneousComponentMemMove
  have hLogIdentityTargetLeLog : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hdiagTargetLeLog hLogIdentityTargetLeLog
  have h2 := mul_le_mul_of_nonneg_left shrinkInProof hLogIdentityTargetLeLog
  unfold elimEqMatrix at homogeneousComponentMemMove ⊢
  simp only [Function.comp] at homogeneousComponentMemMove hSumLeSumIdentityTargetLeLog
  linarith

theorem target_le_log {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition (2 * m * h) k)
      (μ : LamDenseIsDenseLamData (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ), DistBoundDistCondition F.d →
      (∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) →
      F.val (labelledTensor (elimEqMatrix L τ) fun e => elimCenterInvariant (existsTop e)) + h * k * q * Real.log (Fintype.card Q) * distBoundCutAndInteriorCoordinates F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [dist_le_target (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hdiagTargetLeLog⟩ hm
  obtain ⟨γ, hγ, hHdiagTargetLeLog⟩ :=
    dist_bound_lattice_distance_bounds withLpToLp 2 κ two_pos hκ (dist_bound_pull_eq_sum m) (PairCondition.dist_bound_identity_valuation_lt_one hm) PairCondition.is_le_div_le_of_le_mul_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : distBoundCutAndInteriorCoordinates F.d < 8 * √2 - γ
  ·
    have hLogBoundIdentityTargetLeLog := log_bound_tensor_valuation F (elimEqMatrix L τ) (PairCondition.valuationLtOneLabelSpaceGeometry m) (fun e => elimCenterInvariant (existsTop e))
      fun _ => PairCondition.size_le_pow_valuation_lt_one hm hd _
    rw [card_identity_target_le_log] at hLogBoundIdentityTargetLeLog
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hLogBoundIdentityTargetLeLog
    have algebraMapTargetLeLog : 0 ≤ σ := (F.value_nonneg_labelled_tensor _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at hLogBoundIdentityTargetLeLog
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.is_galois_le_finrank
    simp only [distBoundCutAndInteriorCoordinates, TensorValuation.comap_submodule_identity_tensor_valuation, not_lt] at hdiag
    obtain ⟨Φ, hlip, valuationAlgebraMapConvexHullLeSum⟩ := hHdiagTargetLeLog G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := hdiagTargetLeLog h hh G ι Φ hlip valuationAlgebraMapConvexHullLeSum
    have hvalImpl := log_bound_icc_max_data G hg L τ μ hμ (fun s => Φ (withLpToLpLabelSpaceGeometry s)) (fun e => Φ (withLpToLpCutAndInteriorCoordinates e))
      (fun s l => ι (target (oneLeValuation s) l)) (fun e => ι (elimCenterInvariant (existsTop e))) (fun s => hσ (oneLeValuation s))
      (fun s l => (hlip _ _ (PairCondition.add_bound_le s) (PairCondition.is_le_add_bound_le _)).trans_eq (PairCondition.fwd_abs_sub_comm s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (PairCondition.mul_bound_in_proof_valuation_lt_one hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add hvalImpl h1).trans_eq ?_
    ring

end GridTensorNetworks

end ArithmeticProofFramework
