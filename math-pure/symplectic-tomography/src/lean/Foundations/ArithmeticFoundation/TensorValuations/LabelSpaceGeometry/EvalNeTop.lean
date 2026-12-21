-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DivNatMid
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule

@[expose] public section

open Finset

namespace ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory

theorem div_nat_eq_sum {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have hdivImpl : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [hdivImpl, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : TendstoFinsetSumCondition m → P) (Φ : EuclideanPlane → P)

def ElimExpCondition : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def CondSuccCondition (κ : ℝ) : Prop := ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (withLpToLp p)| ≤ κ

noncomputable def evalNeTop (s : LamDenseIsDenseLamData (2 * m * h)) (l : WeierstrassCurveSubmodule) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (withLpToLpLabelSpaceGeometry s)) (ι (target (oneLeValuation s) l)) - F.d (Φ (withLpToLpCutAndInteriorCoordinates (succCastSucc s l))) (ι (target (oneLeValuation s) l)))

variable {F Φ}

theorem ElimExpCondition.trans_eq_false_eq_true_le (hΦ : ElimExpCondition F Φ) (s : LamDenseIsDenseLamData g) (l : WeierstrassCurveSubmodule) :
    F.d (Φ (withLpToLpLabelSpaceGeometry s)) (Φ (withLpToLpCutAndInteriorCoordinates (succCastSucc s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (add_bound_le s) (is_le_add_bound_le _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [mid_identity_mv_polynomial_eq_aeval s i, mid_identity_lam_dense_is_dense_lam_data, fin_cases_in_proof_div_nat_mid]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_identity_bool, abs_of_nonneg hg]
  · simp only [ite_true, mid_identity_div_nat_in_proof, abs_neg, abs_of_nonneg hg]

theorem ElimExpCondition.mid_bound (hΦ : ElimExpCondition F Φ) (s : LamDenseIsDenseLamData (2 * m * h)) (i : Fin 2) (b : Bool) :
    evalNeTop F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (oneLeValuation s) (i, b))) -
        F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (oneLeValuation s) (i, b)))) := by
  have h₁ := F.add_bound_comap_submodule (Φ (withLpToLpCutAndInteriorCoordinates (succCastSucc s (i, !b)))) (Φ (withLpToLpLabelSpaceGeometry s)) (ι (target (oneLeValuation s) (i, b)))
  have h₂ := hΦ.trans_eq_false_eq_true_le s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.or_comm_eq] at h₂
  rw [evalNeTop]
  rw [mid_identity_lam_dense_is_dense_lam_data] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem ElimExpCondition.sum_le_pow_eval_ne_top (hΦ : ElimExpCondition F Φ) (hι : CondSuccCondition F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, evalNeTop F ι Φ (toExtArgsOps i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (mvPolynomialEqAeval i (divNatInProof (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (toExtArgsOps i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := pow_le_dist_div_nat_mid hm i b a r
    have h₁ := abs_le.1 (hι _ (div_nat_le i (div_le_of_le_mul_zero_le_two_le (Nat.mul_le_mul_right h a.2.le)) (mid_bound_div_nat_mid r))
      (target (toExtArgsOps i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (div_nat_le i (div_le_of_le_mul_zero_le_two_le (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (mid_bound_div_nat_mid r)) (target (toExtArgsOps i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, evalNeTop F ι Φ (toExtArgsOps i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [to_ext_eq_x, to_ext_eq_r, to_ext_identity] using hΦ.mid_bound ι (toExtArgsOps i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, div_nat_eq_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem ElimExpCondition.sum_le_pow_label_space_geometry (hΦ : ElimExpCondition F Φ) (hι : CondSuccCondition F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, evalNeTop F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_eq_to_ext l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sum_le_pow_eval_ne_top hι hm l.1 l.2 r).trans_eq (by simp)

theorem CondSuccCondition.target_abs_sub_le (hι : CondSuccCondition F ι Φ κ) (s : LamDenseIsDenseLamData (2 * m * h)) (l : WeierstrassCurveSubmodule) :
    |F.d (Φ (withLpToLpLabelSpaceGeometry s)) (ι (target (oneLeValuation s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (add_bound_le s) _) (dist_target s l))

theorem CondSuccCondition.exists_top_le_add (hι : CondSuccCondition F ι Φ κ) (e : MvPolynomialMatrix (2 * m * h)) :
    F.d (Φ (withLpToLpCutAndInteriorCoordinates (lastInProof e))) (ι (elimCenterInvariant (existsTop e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (is_le_add_bound_le (lastInProof e)) (elimCenterInvariant (existsTop e)))).2
  linarith [dist_bound_div_nat_mid e]

end ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory
