-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SpaceNeZero
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Telescope
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialSumEstimate
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialDistinct
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

theorem log_le_polynomial_polynomial_identity (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (elimResidualByPow p y) - F.g (elimResidualByPow a y)) * Real.log (Fintype.card I) -
        (F.g (elimResidualByPow p y) * Real.log 2 + 2 * F.g (elimResidualByPow p y) * Real.log R) ≤
      F.val (labelledTensor (sMul T u c) (elimResidualByPow b y)) - F.val (labelledTensor (sMul T u c) (elimResidualByPow p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := j_identity_space_ne_zero G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (polynomial_bound_polynomial_sum_estimate_planar_tensor_families F.toTensorValuation w T u c y a p).trans (add_le_add_left (log_height_le_log T u c F ha) _)
  have stop := (polynomial_bound_polynomial_sum_estimate F.toTensorValuation w T u c y b p hG).trans
    (add_le_add_left ((star_identity_identity T u c F.toTensorValuation y b p).trans (log_height_le_log T u c F hp)) _)
  have middle := elim_le_polynomial F.toTensorValuation w u c y p A hinj fun j => polynomial_distinct_planar_tensor_families F.toTensorValuation u c hG h0 (hA j) hR (elimResidualByPow p y)
  have conv := (convex_on_gt_polynomial F (residualByPow w T u c) (elimResidualByPow p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.value_nonneg_label_space_geometry (elimResidualByPow a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.value_nonneg_label_space_geometry (elimResidualByPow p y))
  simp only [elimPlanarTensorFamilies] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem mul_action_is_pretransitive (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem MatrixAlgCondition.finrank_eq_submodule (hG : MatrixAlgCondition G T u c) (k : ℕ) : MatrixAlgCondition (Fin k → G) (tensorPower k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem polynomial_identity_option (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (labelledTensor (sMul (tensorPower k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (labelledTensor (sMul T u c) y') := by
  rw [← F.pow]
  refine F.congr (ProtectedCondition.of_isomorphic (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [sMul, ArithmeticProofFramework.tensorPower, prod_ite_zero, funext_iff]

theorem polynomial_identity_planar_tensor_families (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (elimResidualByPow p y) - F.g (elimResidualByPow a y)) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimResidualByPow b y)) - F.val (labelledTensor (sMul T u c) (elimResidualByPow p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine a_nonpos_telescope (C := F.g (elimResidualByPow p y) * Real.log 2 + 2 * F.g (elimResidualByPow p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (elimResidualByPow p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := mul_action_is_pretransitive (G := G) (I := I) k
  have h := log_le_polynomial_polynomial_identity F (hG.finrank_eq_submodule k) (value_ne_zero_node_gt_add h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [polynomial_identity_option, polynomial_identity_option, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
