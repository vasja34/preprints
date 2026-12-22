module

public import BeyondFixedMarks.Series

@[expose] public section

/-! Two schedules. The Boolean flag decides whether the inequality is strict. -/

noncomputable section
namespace BeyondFixedMarks
open Filter Topology

def budget (c : ℝ) (n : ℕ) : ℕ := ⌈1 / c^n⌉₊

theorem budget_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < budget c n :=
  Nat.ceil_pos.mpr (by positivity)

theorem scaled_budget {c : ℝ} (hc : 0 < c) (lt : c ≤ 1) (n : ℕ) :
    1 ≤ budget c n * c^n ∧ (budget c n : ℝ) * c^n ≤ 2 := by
  have pos := pow_pos hc n
  refine ⟨(div_le_iff₀ pos).mp (Nat.le_ceil _),?_⟩
  calc
    _ ≤ (1 / c^n + 1) * c^n :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le pos.le
    _ = 1 + c^n := by rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul]
    _ ≤ 2 := by linarith [pow_le_one₀ hc.le lt (n := n)]

theorem scaled_load {c r : ℝ} (hc : 0 < c) (lt : c ≤ 1) (hr : 0 ≤ r) (n : ℕ) :
    (r/c)^n ≤ budget c n * r^n ∧ (budget c n : ℝ) * r^n ≤ 2 * (r/c)^n := by
  have e : (budget c n : ℝ) * r^n = (budget c n * c^n) * (r/c)^n := by
    rw [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos hc n).ne']
  rw [e]
  exact ⟨le_mul_of_one_le_left (by positivity) (scaled_budget hc lt n).1,
    mul_le_mul_of_nonneg_right (scaled_budget hc lt n).2 (by positivity)⟩

def schedule (c : ℝ) (strict : Bool) : Schedule where
  width k := (k+1)*(k+1) + (if strict then k+1 else 0)
  count k := budget c ((k+1)*(k+1))
  positive k := by positivity

theorem load_eq (c r : ℝ) (b : Bool) (k : ℕ) :
    (schedule c b).load r k =
      (budget c ((k+1)*(k+1)) * r^((k+1)*(k+1))) * (if b then r^(k+1) else 1) := by
  cases b <;> simp [Schedule.load, schedule, pow_add, mul_assoc]

theorem below {c r : ℝ} (hc : 0 < c) (lt : c < 1) (hr : 0 ≤ r) (h : r < c)
    (b : Bool) : Summable ((schedule c b).load r) := by
  have pos := div_nonneg hr hc.le
  have u := (div_lt_one hc).mpr h
  refine Summable.of_nonneg_of_le (Schedule.load_nonneg _ hr) (fun k => ?_)
    ((summable_geometric_of_lt_one pos u).mul_left 2)
  rw [load_eq]
  have small : (if b then r^(k+1) else 1) ≤ 1 := by
    split
    · exact pow_le_one₀ hr (h.trans lt).le
    · exact le_rfl
  refine (mul_le_of_le_one_right (by positivity) small).trans
    ((scaled_load hc lt.le hr _).2.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos u.le (by nlinarith)) (by norm_num)

theorem strict_tie {c : ℝ} (hc : 0 < c) (lt : c < 1) :
    Summable ((schedule c true).load c) := by
  refine Summable.of_nonneg_of_le (Schedule.load_nonneg _ hc.le) (fun k => ?_)
    ((summable_geometric_of_lt_one hc.le lt).mul_left 2)
  rw [load_eq, ite_eq_left rfl]
  exact mul_le_mul (scaled_budget hc lt.le _).2
    (pow_le_pow_of_le_one hc.le lt.le (Nat.le_succ k)) (by positivity) (by norm_num)

theorem weak_above {c r : ℝ} (hc : 0 < c) (lt : c < 1) (h : c ≤ r) :
    ¬ Summable ((schedule c false).load r) := by
  intro hs
  obtain ⟨k,hk⟩ := (hs.tendsto_atTop_zero.eventually_lt_const one_pos).exists
  rw [load_eq,ite_eq_right (by decide : ¬ false = true),mul_one] at hk
  exact hk.not_ge ((one_le_pow₀ ((one_le_div hc).mpr h)).trans
    (scaled_load hc lt.le (hc.le.trans h) _).1)

theorem strict_above {c r : ℝ} (hc : 0 < c) (lt : c < 1) (h : c < r) :
    ¬ Summable ((schedule c true).load r) := by
  have hr := hc.trans h
  have gt := (one_lt_div hc).mpr h
  have ev := (tendsto_pow_atTop_atTop_of_one_lt gt).eventually (eventually_ge_atTop (1/r))
  intro hs
  obtain ⟨k,hk,b⟩ := (ev.and (hs.tendsto_atTop_zero.eventually_lt_const one_pos)).exists
  rw [load_eq,ite_eq_left rfl] at b
  apply b.not_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (scaled_load hc lt.le hr.le _).1 (pow_nonneg hr.le (k+1)))
  rw [pow_mul, ← mul_pow]
  exact one_le_pow₀ ((div_le_iff₀ hr).mp (hk.trans (pow_le_pow_right₀ gt.le (Nat.le_succ k))))

theorem cut_law {c r : ℝ} (hc : 0 < c) (lt : c < 1) (hr : 0 ≤ r) (b : Bool) :
    (¬ Summable ((schedule c b).load r)) ↔ (if b then c < r else c ≤ r) := by
  rcases lt_trichotomy r c with l | e | g
  · simp [below hc lt hr l b,l.not_ge,l.not_gt]
  · subst r
    cases b
    · simp [weak_above hc lt le_rfl]
    · simp [strict_tie hc lt]
  · cases b
    · simp [weak_above hc lt g.le,g.le]
    · simp [strict_above hc lt g,g]

end BeyondFixedMarks
