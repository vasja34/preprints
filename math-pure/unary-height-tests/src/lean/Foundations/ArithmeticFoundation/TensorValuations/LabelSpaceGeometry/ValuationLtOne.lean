-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.TensorValuationSpec

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.PairCondition
variable {g m : ℕ}

theorem dist_le_add_valuation_lt_one (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem add_bound_valuation_lt_one {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem add_le_mul_valuation_lt_one (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem add_bound_le (s : LamDenseIsDenseLamData g) (i : Fin 2) : |withLpToLpLabelSpaceGeometry s i| ≤ 2 :=
  add_bound_valuation_lt_one (by positivity) (add_le_mul_valuation_lt_one (s i))

theorem is_le_add_bound_le (e : MeasureProdCondition g) (i : Fin 2) : |withLpToLpCutAndInteriorCoordinates e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [withLpToLpCutAndInteriorCoordinates]
  split_ifs
  · exact add_bound_valuation_lt_one (by positivity) (by linarith)
  · exact add_bound_valuation_lt_one (by positivity) (add_le_mul_valuation_lt_one e.2.2)

theorem fwd_abs_sub_comm (s : LamDenseIsDenseLamData g) (l : WeierstrassCurveSubmodule) :
    |withLpToLpLabelSpaceGeometry s 0 - withLpToLpCutAndInteriorCoordinates (succCastSucc s l) 0| + |withLpToLpLabelSpaceGeometry s 1 - withLpToLpCutAndInteriorCoordinates (succCastSucc s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [withLpToLpLabelSpaceGeometry, withLpToLpCutAndInteriorCoordinates, succCastSucc, -one_div, fwd, bwd]

theorem is_le_div_le_of_le_mul_le (p : TendstoFinsetSumCondition m) (i : Fin 2) : |withLpToLp p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [withLpToLp]
  rw [abs_le]
  constructor <;> linarith

theorem dist_bound_identity_valuation_lt_one (hm : 0 < m) (a b : Bool) :
    withLpToLp (dist_bound_pull_eq_sum m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [withLpToLp, dist_bound_pull_eq_sum, this] <;> norm_num

def valuationLtOneLabelSpaceGeometry (m : ℕ) : TendstoFinsetSumCondition m := fun _ => ⟨2 * m, by omega⟩

theorem size_le_pow_valuation_lt_one (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d) (p : TendstoFinsetSumCondition m) : d (valuationLtOneLabelSpaceGeometry m) p ≤ 4 := by
  have h0 : ∀ i, withLpToLp (valuationLtOneLabelSpaceGeometry m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [withLpToLp, valuationLtOneLabelSpaceGeometry, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_add_valuation_lt_one _ _).trans ?_)
  · have := congrArg (fun natDegreeEqEval => (natDegreeEqEval.1 0 : ℕ)) h
    cases a <;> simp [valuationLtOneLabelSpaceGeometry, dist_bound_pull_eq_sum] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [is_le_div_le_of_le_mul_le p 0, is_le_div_le_of_le_mul_le p 1]

private theorem a_identity_valuation_lt_one (hm : 0 < m) {a b a' b' : Bool} (h : dist_bound_pull_eq_sum m a b = dist_bound_pull_eq_sum m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [dist_bound_pull_eq_sum] at h0 h1 ⊢ <;> omega

private theorem dist_bound_bound (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (dist_bound_pull_eq_sum m a b) (dist_bound_pull_eq_sum m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_add_valuation_lt_one _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := a_identity_valuation_lt_one hm h1
    obtain ⟨rfl, rfl⟩ := a_identity_valuation_lt_one hm h2
    simp at h
  · rw [dist_bound_identity_valuation_lt_one hm, dist_bound_identity_valuation_lt_one hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem mul_bound_in_proof_valuation_lt_one (hm : 0 < m) (F : TensorValuation (TendstoFinsetSumCondition m)) (hd : DistBoundDistCondition F.d) : distBoundCutAndInteriorCoordinates F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (dist_bound_pull_eq_sum m a b) (dist_bound_pull_eq_sum m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.value_nonneg_comap_submodule ..) (dist_bound_bound hm hd h) 2
  have hq := F.dist_bound_mul_mem_of_real (dist_bound_pull_eq_sum m true true) (dist_bound_pull_eq_sum m true false) (dist_bound_pull_eq_sum m false false) (dist_bound_pull_eq_sum m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold distBoundCutAndInteriorCoordinates
  generalize F.d (dist_bound_pull_eq_sum m true true) (dist_bound_pull_eq_sum m false false) = x at hq ⊢
  generalize F.d (dist_bound_pull_eq_sum m true false) (dist_bound_pull_eq_sum m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end GridTensorNetworks.PairCondition

end ArithmeticProofFramework
