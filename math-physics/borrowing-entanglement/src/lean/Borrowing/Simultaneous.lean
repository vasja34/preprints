module

public import Borrowing.Hierarchy
public import Borrowing.MomentIdentity

@[expose] public section

/-! At one depth the same list works for every order up to that depth. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m k n l : ℕ} {r p : Spectrum m}

def depthCost (m k : ℕ) := 1 + 2*(m:ℝ)*(k.factorial:ℝ)
def allOrdersBudget (m k : ℕ) := momentBudget m k * depthCost m k * 2^k

theorem depth_ge (m k : ℕ) : 1 ≤ depthCost m k :=
  le_add_of_nonneg_right (by positivity)

theorem depth_accuracy {L : ℝ} (hl : 0 ≤ L) (h : agrees l r p) (k : ℕ) :
    accuracy k L r p (depthCost m k * (1+L)^(k-l)) := by
  have ht : 1 ≤ 1+L := by linarith
  have hc := one_le_mul_of_one_le_of_one_le (depth_ge m k) (one_le_pow₀ (n:=k-l) ht)
  refine ⟨hc,?_⟩
  intro j hj
  by_cases he : j < l
  · rw [h j he,sub_self,abs_zero,mul_zero]; exact zero_le_one.trans hc
  have hv : |moment p j - moment r j| ≤ depthCost m k := by
    apply (difference_size p r j).trans
    rw [polyBound,depthCost]
    have hf : (j.factorial:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj.le
    linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) m)]
  rw [mul_comm (depthCost m k)]
  exact mul_le_mul (pow_le_pow_right₀ ht (by omega : k-j ≤ k-l)) hv
    (abs_nonneg _) (by positivity)

theorem simultaneous (m k n : ℕ) [NeZero m] [NeZero k] [NeZero n] (hl : width k ≤ log n)
    (r p : Spectrum m) (l : ℕ) (hlk : l ≤ k) (h : agrees l r p) :
    (log n)^l * cost (profile k n) r p ≤ allOrdersBudget m k := by
  have hp := (width_pos k).trans_le hl
  have h1 := moment_accuracy m k n hl r p _ (depth_accuracy hp.le h k)
  have h2 : (1+log n)^(k-l) ≤ (2:ℝ)^k * (log n)^(k-l) := by
    apply (pow_le_pow_left₀ (show 0 ≤ 1+log n by positivity)
      (show 1+log n ≤ 2*log n by linarith [width_ge k]) _).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k l))
      (by positivity)
  have hc := moment_budget_pos m k
  have ht := zero_lt_one.trans_le (depth_ge m k)
  have he := mul_le_mul_of_nonneg_left h2 (mul_pos hc ht).le
  apply le_of_mul_le_mul_right _ (pow_pos hp (k-l))
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hlk,allOrdersBudget]
  linarith only [h1,he]

def fullDepth (m : ℕ) := 2*m-1

theorem universal_order (m : ℕ) [NeZero m] (r p : Spectrum m) (hne : sorted r ≠ sorted p) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ fullDepth m ∧ agrees l r p ∧ moment p l ≠ moment r l ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ log (n+1 : ℕ)^l * best (n+1) r p ∧
    log (n+1 : ℕ)^l * best (n+1) r p ≤
      log (n+1 : ℕ)^l * cost (profile (fullDepth m) (n+1)) r p ∧
    log (n+1 : ℕ)^l * cost (profile (fullDepth m) (n+1)) r p ≤ C := by
  obtain ⟨l,hl,hk,h,hd⟩ := first_mismatch hne
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlk : l ≤ fullDepth m := by unfold fullDepth; omega
  let _ : NeZero (fullDepth m) := ⟨by omega⟩
  let _ : NeZero l := ⟨by omega⟩
  have hc := moment_budget_pos m (fullDepth m)
  have ht := zero_lt_one.trans_le (depth_ge m (fullDepth m))
  refine ⟨l,hl,hlk,h,hd,_,allOrdersBudget m (fullDepth m),
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hd)) (converse_budget_pos m l),
    by unfold allOrdersBudget; positivity,?_⟩
  filter_upwards [log_rank_limit.eventually (eventually_ge_atTop (width (fullDepth m)))] with n hn
  have hu : width l ≤ width (fullDepth m) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlk) (by norm_num)
  refine ⟨(hierarchy m l _ (hu.trans hn) r p h).1,?_,simultaneous m _ _ hn r p l hlk h⟩
  exact mul_le_mul_of_nonneg_left (best_le _ _ _) (pow_nonneg (log_natCast_nonneg _) _)

end Borrowing
