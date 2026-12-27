-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.TargetLeLog
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.ExpLen
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.TargetPush
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.Below
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.EncodeBound

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks IntegralPushTheory

private theorem polynomial_bound_cut_and_interior_coordinates_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : TensorValuation Λ} (hF : F.MemUnivCondition) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : MemExpCondition MemConstMaxMaxData.memUniv S (tensorKroneckerProduct (tensorPower a T₁) (tensorPower β T₂))) :
    F.val (labelledTensor S id) ≤ a * F.val (labelledTensor T₁ id) + β * F.val (labelledTensor T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (TensorValuation.DistLeAdd.le' hF ((h₁.1.finrank_eq_submodule _).kronecker_map_eq_trace (h₂.1.finrank_eq_submodule _)) (value_ne_zero_of_isomorphic (value_ne_zero_node_gt_add h₁.2 _) (value_ne_zero_node_gt_add h₂.2 _)) h id).trans
    (F.mul_le_max ..)

private theorem log_le_polynomial_cut_and_interior_coordinates_le {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ} (hL : ArithmeticCondition L e b) (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : hkjInProof ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.MemUnivCondition)
    (hc₁ : ∀ D : (WeierstrassCurveSubmodule → Q) → ℚ, (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingleTargetPush) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleLiouvilleFlats m) distTargetPush u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (labelledTensor (L 0) euclideanSpaceSingleTargetPush) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := coeff_eq_mv_polynomial (L 0)
  have h₁ : Integral (framePre m D) ∧ framePre m D ≠ 0 := ⟨integral_frame_pre hint, frame_pre_ne_zero hm hD0⟩
  have h₂ := And.intro (integral_exp_len (E := liouvilleLiouvilleFlats m) (len := distTargetPush) (ρ := Real.log (Fintype.card Q)))
    (exp_len_ne_zero (len := distTargetPush) (ρ := Real.log (Fintype.card Q)) (injective_pos hm))
  have hle := mem_univ_below hL hErrBound (fun h k hh => log_bound_icc_max_data hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have hvalImpl := polynomial_bound_cut_and_interior_coordinates_le (F := F.comapSubmodule withLpToLp) (TensorValuation.DistLeAdd.comap_submodule hF withLpToLp) h₁ h₂ hle
  have hlowImpl := log_le_comap_submodule (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hlowImpl
  push_cast at *
  linarith

theorem cut_and_interior_coordinates_le (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MemUnivCondition → ∀ (D : (WeierstrassCurveSubmodule → Q) → ℚ) (Z : (WeierstrassCurveSubmodule → Q) → ℤ),
      (∀ z, |(cutAndInteriorCoordinates Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (labelledTensor D euclideanSpaceSingleTargetPush) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hAndEventuallyGtAtTop⟩ := ((target_le_log hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := valuation_identity_sum_le_log hm
  set β := ⌈hkjInProof ε' m q (ρ + 2) + 1⌉₊
  have differentiableOnEqExp : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((differentiableOnEqExp.eventually_ge_atTop (Real.log 2 / ε')).and (differentiableOnEqExp.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, submoduleZModCutAndInteriorCoordinatesLe, hconst⟩ := hq₀ _ hQ
  have hQ2Impl : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans hQ2Impl) (Nat.le_ceil K)
  have key := log_le_polynomial_cut_and_interior_coordinates_le (encode_bound_card hQ2Impl hE hD') (finsupp_bound (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 submoduleZModCutAndInteriorCoordinatesLe) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have hD2Impl : F.val (labelledTensor (encodeBound D Z 0) euclideanSpaceSingleTargetPush) = F.val (labelledTensor D euclideanSpaceSingleTargetPush) := F.smul two_ne_zero D euclideanSpaceSingleTargetPush
  have hTendstoGtLog : hkjInProof ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [hkjInProof, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ hkjInProof ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (value_nonneg_below hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [hD2Impl, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hAndEventuallyGtAtTop) hu
  rw [hTendstoGtLog] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end ArithmeticProofFramework
