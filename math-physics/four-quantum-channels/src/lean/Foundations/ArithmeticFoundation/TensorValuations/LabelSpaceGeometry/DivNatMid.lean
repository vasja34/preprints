-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory

noncomputable def mvPolynomialEqAeval (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem div_nat_le (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |mvPolynomialEqAeval i x y j| ≤ 2 := by
  simp only [mvPolynomialEqAeval]
  split_ifs <;> assumption

theorem fin_cases_in_proof_div_nat_mid (i : Fin 2) (x x' y : ℝ) :
    |mvPolynomialEqAeval i x y 0 - mvPolynomialEqAeval i x' y 0| + |mvPolynomialEqAeval i x y 1 - mvPolynomialEqAeval i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [mvPolynomialEqAeval]

theorem dist_eq_pow (i : Fin 2) (x y x' y' : ℝ) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [mvPolynomialEqAeval, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem sub_le_dist_div_nat_mid (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') := by
  rw [dist_eq_pow]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_le_add_div_nat_mid (i : Fin 2) (x y x' y' : ℝ) : dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + |y - y'| := by
  rw [dist_eq_pow, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_le_pow_div_nat_mid (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (mvPolynomialEqAeval i x y) (mvPolynomialEqAeval i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [dist_eq_pow, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def divNatInProof (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem div_le_of_le_mul_zero_le_two_le {n : ℕ} (hn : n ≤ g) : |divNatInProof g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [divNatInProof, abs_le]
  constructor <;> linarith

theorem mid_bound_div_nat_mid (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_identity_bool (g n : ℕ) : mid g n - divNatInProof g n = 1 / g := by
  rw [mid, divNatInProof]; ring

theorem mid_identity_div_nat_in_proof (g n : ℕ) : mid g n - divNatInProof g (n + 1) = -(1 / g) := by
  rw [mid, divNatInProof]; push_cast; ring

theorem mul_eq_sub_div_nat_mid (hh : 0 < h) (a : ℕ) : divNatInProof (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [divNatInProof]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem mid_mem_icc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def toExtArgsOps (i : Fin 2) (x r : Fin g) : LamDenseIsDenseLamData g := fun j => if j = i then x else r

@[simp] theorem to_ext_eq_x (i : Fin 2) (x r : Fin g) : toExtArgsOps i x r i = x := ite_eq_left rfl

@[simp] theorem to_ext_eq_r (i : Fin 2) (x r : Fin g) : toExtArgsOps i x r i.rev = r := by
  fin_cases i <;> rfl

theorem to_ext_identity {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : oneLeValuation (toExtArgsOps i x r) = toExtArgsOps i x.divNat r.divNat := by
  funext j
  simp only [oneLeValuation, toExtArgsOps]
  split_ifs <;> rfl

theorem sum_eq_to_ext (i : Fin 2) (f : LamDenseIsDenseLamData g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (toExtArgsOps i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => toExtArgsOps i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem mid_identity_mv_polynomial_eq_aeval (s : LamDenseIsDenseLamData g) (i : Fin 2) : withLpToLpLabelSpaceGeometry s = mvPolynomialEqAeval i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem mid_identity_label_space_geometry (e : MeasureProdCondition g) : withLpToLpCutAndInteriorCoordinates e = mvPolynomialEqAeval e.1 (divNatInProof g e.2.1) (mid g e.2.2) := rfl

theorem mid_identity_lam_dense_is_dense_lam_data (s : LamDenseIsDenseLamData g) (i : Fin 2) (b : Bool) :
    withLpToLpCutAndInteriorCoordinates (succCastSucc s (i, b)) = mvPolynomialEqAeval i (divNatInProof g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem add_bound_le (s : LamDenseIsDenseLamData g) (j : Fin 2) : |withLpToLpLabelSpaceGeometry s j| ≤ 2 := mid_bound_div_nat_mid (s j)

theorem is_le_add_bound_le (e : MeasureProdCondition g) (j : Fin 2) : |withLpToLpCutAndInteriorCoordinates e j| ≤ 2 :=
  div_nat_le _ (div_le_of_le_mul_zero_le_two_le (Nat.lt_succ_iff.1 e.2.1.2)) (mid_bound_div_nat_mid _) j

theorem target_eq_with_lp (α : LamDenseIsDenseLamData (2 * m)) (i : Fin 2) (b : Bool) : withLpToLp (target α (i, b)) =
    mvPolynomialEqAeval i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLpToLp, target, mvPolynomialEqAeval] <;> field_simp <;> ring

theorem sub_identity_div_nat_mid (e : MvPolynomialMatrix (2 * m)) :
    withLpToLp (elimCenterInvariant e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLpToLp, elimCenterInvariant, mvPolynomialEqAeval] <;> field_simp <;> ring

theorem mid_identity_div_nat_mid (e : MvPolynomialMatrix g) : withLpToLpCutAndInteriorCoordinates (lastInProof e) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [mid_identity_label_space_geometry]
  cases b
  · simp [lastInProof, divNatInProof]
  · simp only [lastInProof, divNatInProof, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_bound_div_nat_mid (e : MvPolynomialMatrix (2 * m * h)) : dist (withLpToLpCutAndInteriorCoordinates (lastInProof e)) (withLpToLp (elimCenterInvariant (existsTop e))) ≤ 1 / m := by
  have hvImpl := mid_mem_icc e.2.2
  have hExistsTopEqDivNat : withLpToLp (elimCenterInvariant (existsTop e)) = mvPolynomialEqAeval e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    sub_identity_div_nat_mid _
  rw [mid_identity_div_nat_mid, hExistsTopEqDivNat]
  refine (dist_le_add_div_nat_mid ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg hvImpl.1]
  exact hvImpl.2

theorem dist_target (s : LamDenseIsDenseLamData (2 * m * h)) (l : WeierstrassCurveSubmodule) :
    |dist (withLpToLpLabelSpaceGeometry s) (withLpToLp (target (oneLeValuation s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := mid_mem_icc (s i)
  have hvImpl := mid_mem_icc (s i.rev)
  rw [mid_identity_mv_polynomial_eq_aeval s i, target_eq_with_lp]
  simp only [oneLeValuation]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := sub_le_dist_div_nat_mid i x y (a + σ) β
  have h2 := dist_le_add_div_nat_mid i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg hvImpl.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, hvImpl.1, hvImpl.2]

theorem pow_le_dist_div_nat_mid (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) (a * h)) (mid (2 * m * h) r)) (withLpToLp (target (toExtArgsOps i a r.divNat) (i, b))) -
        dist (mvPolynomialEqAeval i (divNatInProof (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (withLpToLp (target (toExtArgsOps i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have hvImpl := mid_mem_icc r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hm2Impl : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [target_eq_with_lp, mul_eq_sub_div_nat_mid hh, mul_eq_sub_div_nat_mid hh, to_ext_eq_x, to_ext_eq_r, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hvImpl.1 hvImpl.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := dist_le_pow_div_nat_mid i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := sub_le_dist_div_nat_mid i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := sub_le_dist_div_nat_mid i (x - 1) y (x - 1 +    1) β
    have h₂ := dist_le_pow_div_nat_mid i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end ArithmeticProofFramework.GridTensorNetworks.DivNatRevTheory
