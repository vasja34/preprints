module

public import Borrowing.PositionDistance
public import Borrowing.MiddleRanks
public import Borrowing.MomentDistance

@[expose] public section

/-! The first unmatched information moment gives a sharp order for the optimum. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m k n : ℕ} {p r : Spectrum m} {Q : ℝ}

def momentBudget (m k : ℕ) :=
  √(4 * positionBudget m k * (2+log m)) * (48*width k)^k

theorem moment_budget_pos (m k : ℕ) [NeZero k] : 0 < momentBudget m k := by
  have := log_natCast_nonneg m
  have := width_pos k
  have := position_budget_pos m k
  unfold momentBudget
  positivity

theorem log_size [NeZero n] [NeZero m] (hl : 1 ≤ log n) :
    1+log (↑(n*m) : ℝ) ≤ (2+log m)*log n := by
  rw [Nat.cast_mul,log_mul (by exact_mod_cast NeZero.ne n) (by exact_mod_cast NeZero.ne m)]
  linarith only [hl,mul_le_mul_of_nonneg_left hl (log_natCast_nonneg m)]

theorem moment_total [NeZero k] [NeZero n] [NeZero m] (hg : accuracy k (log n) r p Q) :
    massEnergy k n * cost (profile k n) r p ^ 2 ≤ (positionBudget m k*Q^2) * (1+log (↑(n*m) : ℝ)) := by
  rw [cost_symm,squared_cost,mul_sum]
  have he : ∀ i : Fin (n*m),
      massEnergy k n * (branch (profile k n) p i-branch (profile k n) r i)^2 ≤
      positionBudget m k * Q^2 * (1/slot i) := by
    intro i
    have h := moment_position i hg
    rw [heightsAt,heightsAt,← mul_sub,mul_pow,sq_sqrt (mass_energy_positive k n).le] at h
    rw [mul_one_div,le_div_iff₀' (slot_pos i)]
    exact h
  apply (sum_le_sum fun i _ => he i).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (position_budget_pos m k).le (sq_nonneg Q))
  simpa only [← Fin.sum_univ_eq_sum_range,rankX,slot] using harmonic_upper (n*m)

theorem moment_accuracy (m k n : ℕ) [NeZero m] [NeZero k] [NeZero n] (hl : width k ≤ log n)
    (r p : Spectrum m) (Q : ℝ) (h : accuracy k (log n) r p Q) :
    (log n)^k * cost (profile k n) r p ≤ momentBudget m k*Q := by
  have hp := (width_pos k).trans_le hl
  have hw := width_pos k
  have hd := cost_nonneg (profile k n) r p
  have hc := position_budget_pos m k
  have hg := log_natCast_nonneg m
  have hq := zero_lt_one.trans_le h.1
  have ht := (moment_total (n:=n) h).trans (mul_le_mul_of_nonneg_left
    (log_size (m:=m) (by linarith [width_ge k] : 1 ≤ log n)) (mul_nonneg hc.le (sq_nonneg Q)))
  have hu := (mul_le_mul_of_nonneg_right (mass_energy_scale k hl) (sq_nonneg _)).trans ht
  have hv := le_of_mul_le_mul_right (a:=log n)
    (show ((log n/(48*width k))^k * cost (profile k n) r p)^2 * log n ≤
      (4*positionBudget m k*(2+log m)*Q^2)*log n by
      rw [mul_pow,← pow_mul,Nat.mul_comm k 2]
      linarith only [hu]) hp
  have hx := (le_sqrt_of_sq_le hv)
  rw [sqrt_mul (by positivity),sqrt_sq hq.le,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hx
  rw [momentBudget,mul_right_comm]
  exact hx

theorem moment_upper (m k n : ℕ) [NeZero m] [NeZero k] [NeZero n] (hl : width k ≤ log n)
    (r p : Spectrum m) (h : agrees k r p) :
    (log n)^k * cost (profile k n) r p ≤ momentBudget m k := by
  simpa only [mul_one] using moment_accuracy m k n hl r p 1 (exact_accuracy _ h)

def converseBudget (m k : ℕ) := momentFactor k * (2+log m)^k

theorem converse_budget_pos (m k : ℕ) : 0 < converseBudget m k := by
  have := log_natCast_nonneg m
  unfold converseBudget momentFactor momentMajorant
  positivity

theorem hierarchy (m k n : ℕ) [NeZero m] [NeZero k] [NeZero n] (hl : width k ≤ log n)
    (r p : Spectrum m) (h : agrees k r p) :
    |moment p k-moment r k| / converseBudget m k ≤ (log n)^k * best n r p ∧
    (log n)^k * best n r p ≤ (log n)^k * cost (profile k n) r p ∧
    (log n)^k * cost (profile k n) r p ≤ momentBudget m k := by
  have hp := (width_pos k).trans_le hl
  refine ⟨?_,mul_le_mul_of_nonneg_left (best_le _ _ _) (by positivity),moment_upper m k n hl r p h⟩
  rw [div_le_iff₀ (converse_budget_pos _ _)]
  apply (moment_lower (n:=n) h).trans
  have he := pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg (n*m)))
    (log_size (m:=m) (by linarith [width_ge k] : 1 ≤ log n)) k
  have hf : 0 ≤ momentFactor k := by unfold momentFactor; positivity
  unfold converseBudget
  rw [mul_pow] at he
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hf (best_nonneg (n:=n) r p))]

theorem sharp_order [NeZero m] [NeZero k] (h : agrees k r p) (hd : moment p k ≠ moment r k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ log (n+1 : ℕ)^k * best (n+1) r p ∧
    log (n+1 : ℕ)^k * best (n+1) r p ≤ log (n+1 : ℕ)^k * cost (profile k (n+1)) r p ∧
    log (n+1 : ℕ)^k * cost (profile k (n+1)) r p ≤ C := by
  refine ⟨_,_,div_pos (abs_pos.mpr (sub_ne_zero.mpr hd)) (converse_budget_pos m k),
    moment_budget_pos m k,?_⟩
  filter_upwards [log_rank_limit.eventually (eventually_ge_atTop (width k))] with n hn
  exact hierarchy m k (n+1) hn r p h

end Borrowing
