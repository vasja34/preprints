module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Batch permutation invariance, paired-outcome churn, and cold-batch break-even

Formalizes:
* Invariance of the first winning batch under arbitrary within-batch permutations
* Exact displacement and budget-straddling identities
* Paired contingency-table conservation and equal-total churn (`2 * only_base` flips)
* Cold-start setup amortization break-even inequality
-/

@[expose] public section

namespace ShorterNotFaster

theorem same_hit {α : Type} {x y : List α} (perm : x.Perm y) (hit : α → Prop) :
    (∃ a ∈ x, hit a) ↔ (∃ a ∈ y, hit a) := by
  constructor
  · rintro ⟨a, ha, good⟩
    exact ⟨a, perm.mem_iff.mp ha, good⟩
  · rintro ⟨a, ha, good⟩
    exact ⟨a, perm.mem_iff.mpr ha, good⟩

theorem first_same {α : Type} (x y : ℕ → List α) (hit : α → Prop)
    (perm : ∀ j, (x j).Perm (y j)) (i : ℕ)
    (earlier : ∀ j, j < i → ¬ ∃ a ∈ x j, hit a) (here : ∃ a ∈ x i, hit a) :
    (∀ j, j < i → ¬ ∃ a ∈ y j, hit a) ∧ (∃ a ∈ y i, hit a) := by
  exact ⟨fun j hj h => earlier j hj ((same_hit (perm j) hit).mpr h),
    (same_hit (perm i) hit).mp here⟩

theorem displacement (prev low high withinClass : ℕ) :
    ((prev + high + withinClass : ℕ) : ℤ) - ((prev + low + withinClass : ℕ) : ℤ)
      = (high : ℤ) - (low : ℤ) := by
  omega

theorem straddles {lo hi budget : ℕ} (h : lo ≤ budget) (k : budget < hi)
    {prev count : ℕ} (l : prev < lo) (u : hi ≤ prev + count) :
    prev < budget ∧ budget < prev + count := by
  omega

theorem union_gain (a b i c d j : ℤ) :
    (a + b - i) - (c + d - j) = (a - c) + (b - d) + (j - i) := by
  ring

theorem paired_churn_identity (both onlyBase onlyNew neither : ℕ) :
    (both + onlyBase = both + onlyNew ↔ onlyBase = onlyNew) ∧
    (onlyBase = onlyNew → onlyBase + onlyNew = 2 * onlyBase) ∧
    (both + onlyBase + onlyNew + neither =
      (both + onlyBase) + onlyNew + neither) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem paired_churn_bound (n both onlyBase onlyNew neither total : ℕ)
    (hsum : both + onlyBase + onlyNew + neither = n)
    (hbase : both + onlyBase = total)
    (hnew : both + onlyNew = total) :
    onlyBase = onlyNew ∧ onlyBase + onlyNew ≤ 2 * min total (n - total) := by
  have heq : onlyBase = onlyNew := by omega
  refine ⟨heq, ?_⟩
  rw [Nat.min_def]
  split_ifs <;> omega

theorem paired_union_excess (both onlyBase onlyNew : ℕ)
    (heq : onlyBase = onlyNew) :
    both + onlyBase + onlyNew = (both + onlyBase) + onlyBase := by
  omega

theorem cold_batch_breakeven {setupFast setupSlow stepFast stepSlow : ℝ} {k : ℝ}
    (hstep : stepFast < stepSlow) :
    setupFast + k * stepFast ≤ setupSlow + k * stepSlow ↔
      (setupFast - setupSlow) / (stepSlow - stepFast) ≤ k := by
  have hpos : 0 < stepSlow - stepFast := sub_pos.mpr hstep
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

end ShorterNotFaster
