module

public import Mathlib

@[expose] public section

/-! Survival of the missing rank. Index zero denotes stage one. -/

noncomputable section
namespace BeyondFixedMarks
open Finset Filter Topology

structure Schedule where
  width : ℕ → ℕ
  count : ℕ → ℕ
  positive : ∀ k, 0 < width k

namespace Schedule

def load (s : Schedule) (r : ℝ) (k : ℕ) : ℝ :=
  s.count k * r ^ s.width k

def spent (s : Schedule) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, s.load r k

def miss (s : Schedule) (r : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ range N, (1 - r ^ s.width k) ^ s.count k

def copies (s : Schedule) (N : ℕ) : ℕ :=
  ∑ k ∈ range N, s.count k * s.width k

theorem copies_succ (s : Schedule) (N : ℕ) :
    s.copies (N+1) = s.copies N + s.count N * s.width N := sum_range_succ _ _

theorem miss_succ (s : Schedule) (r : ℝ) (N : ℕ) :
    s.miss r (N+1) = s.miss r N * (1 - r ^ s.width N) ^ s.count N :=
  prod_range_succ _ _

theorem load_nonneg (s : Schedule) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ s.load r k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)

theorem miss_pos (s : Schedule) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (N : ℕ) :
    0 < s.miss r N :=
  prod_pos fun k _ => pow_pos (sub_pos.mpr (pow_lt_one₀ hr lt (s.positive k).ne')) _

theorem one_step {r x : ℝ} (hx : 0 ≤ x) (h : x ≤ r) (lt : r < 1) :
    Real.exp (-(x / (1-r))) ≤ 1-x ∧ 1-x ≤ Real.exp (-x) := by
  have pos := sub_pos.mpr lt
  have small := sub_pos.mpr (h.trans_lt lt)
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 = (1-x) * (x / (1-x) + 1) := by field_simp; ring
    _ ≤ (1-x) * (x / (1-r) + 1) := by
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) small.le

theorem sandwich (s : Schedule) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (N : ℕ) :
    Real.exp (-(s.spent r N / (1-r))) ≤ s.miss r N ∧
    s.miss r N ≤ Real.exp (-s.spent r N) := by
  induction N with
  | zero => simp [miss, spent]
  | succ n ih =>
    have step := one_step (pow_nonneg hr (s.width n))
      (pow_le_of_le_one hr lt.le (s.positive n).ne') lt
    have add : s.spent r (n+1) = s.spent r n + s.load r n := sum_range_succ _ _
    rw [add, add_div, neg_add, Real.exp_add, neg_add, Real.exp_add, miss_succ, load,
      mul_div_assoc, ← mul_neg, ← mul_neg, Real.exp_natCast_mul, Real.exp_natCast_mul]
    constructor
    · exact mul_le_mul ih.1 (pow_le_pow_left₀ (Real.exp_pos _).le step.1 _)
        (by positivity) (s.miss_pos hr lt n).le
    · exact mul_le_mul ih.2 (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hr lt.le)) step.2 _)
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hr lt.le)) _) (Real.exp_pos _).le

/-- A uniform positive gap exists exactly when the sum is finite. -/
theorem gap_iff (s : Schedule) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    (∃ d : ℝ, 0 < d ∧ ∀ N, d ≤ s.miss r N) ↔ Summable (s.load r) := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine summable_of_sum_range_le (s.load_nonneg hr) (c := - Real.log d) ?_
    intro N
    have b := (Real.log_le_iff_le_exp hd).mpr ((h N).trans (s.sandwich hr lt N).2)
    change s.spent r N ≤ _
    linarith
  · intro h
    refine ⟨Real.exp (-((∑' k, s.load r k) / (1-r))),Real.exp_pos _,fun N => ?_⟩
    refine le_trans ?_ (s.sandwich hr lt N).1
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (h.sum_le_tsum _ (fun k _ => s.load_nonneg hr k)) (sub_nonneg.mpr lt.le)))

theorem full_iff (s : Schedule) :
    (¬ ∃ d : ℝ, 0 < d ∧ ∀ N, d ≤ s.miss 1 N) ↔ ∃ k, 0 < s.count k := by
  constructor
  · intro h
    by_contra! z
    apply h
    exact ⟨1,one_pos,fun n => by simp [miss,show ∀ k, s.count k = 0 from fun k => Nat.eq_zero_of_le_zero (z k)]⟩
  · rintro ⟨k,hk⟩ ⟨d,hd,h⟩
    have b := h (k+1)
    rw [miss_succ,one_pow,sub_self,zero_pow hk.ne',mul_zero] at b
    exact hd.not_ge b

end Schedule
end BeyondFixedMarks
