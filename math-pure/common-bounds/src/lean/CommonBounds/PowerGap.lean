module

public import CommonBounds.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Divided differences of powers, including a logarithm on the diagonal -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def powerGap (p n x : ℝ) :=
  if p = n then -(x*Real.log x)*x^(p-1) else (x^p-x^n)/(n-p)

def powerCombination (p n A B x : ℝ) := A*x^p + B*powerGap p n x

variable {p n x A B : ℝ}

theorem gap_same (h : 0 < x) (p : ℝ) : powerGap p p x = -Real.log x*x^p := by
  rw [powerGap,ite_eq_left rfl,Real.rpow_sub_one h.ne']
  field_simp

theorem gap_pos (h : 0 < x) (i : x ≤ 1) (p n : ℝ) : 0 ≤ powerGap p n x := by
  rcases lt_trichotomy p n with a|a|a
  · rw [powerGap,ite_eq_right a.ne]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge h i a.le))
      (sub_nonneg.mpr a.le)
  · subst n
    rw [gap_same h]
    exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h.le i)) (Real.rpow_nonneg h.le _)
  rw [powerGap,ite_eq_right a.ne']
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_ge h i a.le))
    (sub_nonpos.mpr a.le)

theorem gap_zero (i : 0 < p) (j : 0 < n) : powerGap p n 0 = 0 := by
  unfold powerGap
  split <;> simp only [Real.zero_rpow i.ne',Real.zero_rpow j.ne',zero_mul,neg_zero,
    sub_self,zero_div]

theorem gap_continuous (i : 1 ≤ p) (j : 0 ≤ n) : Continuous (powerGap p n) := by
  by_cases e : p = n
  · subst n
    simp only [show powerGap p p = (fun x : ℝ => -(x*Real.log x)*x^(p-1)) by
      funext; exact ite_eq_left rfl]
    exact Real.continuous_mul_log.neg.mul (Real.continuous_rpow_const (sub_nonneg.mpr i))
  rw [show powerGap p n = (fun x : ℝ => (x^p-x^n)/(n-p)) by funext; exact ite_eq_right e]
  exact ((Real.continuous_rpow_const (zero_le_one.trans i)).sub
    (Real.continuous_rpow_const j)).div_const _

theorem gap_deriv (i : 0 < x) (p n : ℝ) :
    HasDerivAt (powerGap p n) (n*powerGap (p-1) (n-1) x - x^(p-1)) x := by
  have g := Real.hasDerivAt_rpow_const (p := p) (Or.inl i.ne')
  by_cases e : p = n
  · subst n
    rw [gap_same i]
    have h := ((Real.hasDerivAt_log i.ne').neg.mul g)
    have t : HasDerivAt (powerGap p p) (-x⁻¹*x^p + -Real.log x*(p*x^(p-1))) x :=
      h.congr_of_eventuallyEq <| (lt_mem_nhds i).mono (fun _ l => gap_same l _)
    convert t using 1
    rw [Real.rpow_sub_one i.ne']
    field_simp
    ring
  have k := Real.hasDerivAt_rpow_const (p := n) (Or.inl i.ne')
  have j : p-1 ≠ n-1 := by intro t; apply e; linarith
  rw [show powerGap p n = (fun y : ℝ => (y^p-y^n)/(n-p)) by funext; exact ite_eq_right e,
    powerGap,ite_eq_right j,show n-1-(p-1) = n-p by ring]
  convert (g.sub k).div_const (n-p) using 1
  have d : n-p ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
  field_simp
  ring

theorem basis_continuous (i : 1 ≤ p) (j : 0 ≤ n) (A B : ℝ) : Continuous (powerCombination p n A B) :=
  ((Real.continuous_rpow_const (zero_le_one.trans i)).const_mul _).add
    ((gap_continuous i j).const_mul _)

theorem basis_zero (i : 0 < p) (j : 0 < n) (A B : ℝ) : powerCombination p n A B 0 = 0 := by
  rw [powerCombination,gap_zero i j,Real.zero_rpow i.ne']
  ring

theorem basis_nonneg (i : 0 < x) (j : x ≤ 1) (a : 0 ≤ A) (b : 0 ≤ B) (p n : ℝ) :
    0 ≤ powerCombination p n A B x :=
  add_nonneg (mul_nonneg a (Real.rpow_nonneg i.le _)) (mul_nonneg b (gap_pos i j _ _))

theorem basis_deriv (i : 0 < x) (p n A B : ℝ) :
    HasDerivAt (powerCombination p n A B) (powerCombination (p-1) (n-1) (p*A-B) (n*B) x) x := by
  convert ((Real.hasDerivAt_rpow_const (p := p) (Or.inl i.ne')).const_mul A).add
    ((gap_deriv i p n).const_mul B) using 1
  · rfl
  unfold powerCombination
  ring

theorem basis_times (i : 0 < x) (p n A B : ℝ) :
    x*powerCombination (p-1) (n-1) (p*A-B) (n*B) x = p*powerCombination p n A B x - B*x^n := by
  unfold powerCombination
  by_cases e : p = n
  · subst n
    rw [gap_same i,gap_same i,Real.rpow_sub_one i.ne']
    field_simp
    ring
  have j : p-1 ≠ n-1 := by intro t; apply e; linarith
  rw [powerGap,ite_eq_right j,powerGap,ite_eq_right e,show n-1-(p-1) = n-p by ring,
    Real.rpow_sub_one i.ne',Real.rpow_sub_one i.ne']
  have d : n-p ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
  field_simp
  ring

theorem gap_shift (i : 0 < x) (p n : ℝ) : x*powerGap (p-1) (n-1) x = powerGap p n x := by
  by_cases e : p = n
  · subst n
    rw [gap_same i,gap_same i,Real.rpow_sub_one i.ne']
    field_simp
  rw [powerGap,ite_eq_right (by intro t; apply e; linarith : p-1 ≠ n-1),powerGap,ite_eq_right e,
    show n-1-(p-1) = n-p by ring,Real.rpow_sub_one i.ne',Real.rpow_sub_one i.ne']
  field_simp

theorem basis_shift (i : 0 < x) (p n A B : ℝ) :
    x*powerCombination (p-1) (n-1) A B x = powerCombination p n A B x := by
  unfold powerCombination
  rw [Real.rpow_sub_one i.ne',mul_add,mul_left_comm x B,gap_shift i]
  field_simp

/-- Evaluate the order without dividing by an exponent difference at equality. -/
def powerScale (p n x : ℝ) :=
  if p = n then x^p*(1-Real.log x) else x^(min p n)

theorem scale_comparison (p n : ℝ) (b : 0 < B) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ ⦃t⦄, 0 < t → t ≤ 1 →
      l*powerScale p n t ≤ powerCombination p n 1 B t ∧ powerCombination p n 1 B t ≤ u*powerScale p n t := by
  rcases lt_trichotomy p n with i|i|i
  · have g := div_pos b (sub_pos.mpr i)
    refine ⟨1,1+B/(n-p),zero_lt_one,by positivity,?_⟩
    intro t t0 t1
    rw [powerScale,ite_eq_right i.ne,min_eq_left i.le,powerCombination,powerGap,ite_eq_right i.ne]
    have k := Real.rpow_le_rpow_of_exponent_ge t0 t1 i.le
    rw [show B*((t^p-t^n)/(n-p)) = (B/(n-p))*(t^p-t^n) by ring]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left k g.le]
    linarith only [mul_nonneg g.le (Real.rpow_nonneg t0.le n)]
  · subst n
    refine ⟨min 1 B,1+B,lt_min zero_lt_one b,by positivity,?_⟩
    intro t t0 t1
    rw [powerScale,ite_eq_left rfl,powerCombination,gap_same t0]
    have v := Real.rpow_nonneg t0.le p
    have j := mul_nonneg (neg_nonneg.mpr (Real.log_nonpos t0.le t1)) v
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) B) v,
        mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) B) j]
    linarith only [j,mul_nonneg b.le v]
  have g := div_pos b (sub_pos.mpr i)
  refine ⟨min 1 (B/(p-n)),1+B/(p-n),lt_min zero_lt_one g,by positivity,?_⟩
  intro t t0 t1
  rw [powerScale,ite_eq_right i.ne',min_eq_right i.le,powerCombination,powerGap,ite_eq_right i.ne']
  rw [show B*((t^p-t^n)/(n-p)) = (B/(p-n))*(t^n-t^p) by rw [← neg_sub p n,div_neg]; ring]
  have k := Real.rpow_le_rpow_of_exponent_ge t0 t1 i.le
  have v := Real.rpow_nonneg t0.le p
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (B/(p-n))) v,
      mul_le_mul_of_nonneg_right (min_le_right 1 (B/(p-n))) (sub_nonneg.mpr k)]
  linarith only [k,mul_nonneg g.le v]

end CommonBounds
