module

public import Borrowing.Lower

@[expose] public section

/-! The list is fixed before either spectrum. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m n : ℕ}

instance [NeZero n] : Nonempty (Catalyst n) := ⟨first n⟩
instance [NeZero m] : Nonempty (Spectrum m) := ⟨purePair m⟩

def budget (m : ℕ) := max (lowerBudget m) (upperBudget m)

theorem budget_nonneg (m : ℕ) : 0 ≤ budget m :=
  (lower_budget_nonneg m).trans (le_max_left _ _)

theorem best_nonneg [NeZero n] (r p : Spectrum m) : 0 ≤ best n r p :=
  le_ciInf fun w => cost_nonneg w r p

theorem optimal_lower [NeZero n] (hl : 16 ≤ log n) (r p : Spectrum m) :
    π*gap r p - lowerBudget m/√(log n) ≤ log n*best n r p := by
  unfold best
  rw [Real.mul_iInf_of_nonneg (by linarith : 0 ≤ log n)]
  exact le_ciInf fun w => entropy_lower m n hl w r p

/-- Finite, uniform, additive, and valid at every face of each simplex. -/
theorem uniform_entropy_estimate (m n : ℕ) [NeZero m] [NeZero n] (hl : 56 ≤ log n)
    (r p : Spectrum m) :
    π*gap r p - budget m/√(log n) ≤ log n * best n r p ∧
    log n * best n r p ≤ log n * cost (sine n) r p ∧
    log n * cost (sine n) r p ≤ π*gap r p + budget m/√(log n) := by
  have h := sqrt_nonneg (log n)
  refine ⟨?_,mul_le_mul_of_nonneg_left (best_le _ _ _) (by linarith),?_⟩
  · exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) h) _)
      (optimal_lower (by linarith) r p)
  · exact (entropy_upper m n hl r p).trans
      (add_le_add_right (div_le_div_of_nonneg_right (le_max_right _ _) h) _)

theorem borrowing_estimate (m n : ℕ) [NeZero m] [NeZero n] (hl : 56 ≤ log n) (p : Spectrum m) :
    π*entropy p - budget m/√(log n) ≤ log n * best n (purePair m) p ∧
    log n * best n (purePair m) p ≤ log n * cost (sine n) (purePair m) p ∧
    log n * cost (sine n) (purePair m) p ≤ π*entropy p + budget m/√(log n) := by
  simpa only [gap_pure] using uniform_entropy_estimate m n hl (purePair m) p

theorem log_rank_limit : Tendsto (fun n : ℕ => log (n+1 : ℕ)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem error_limit (m : ℕ) :
    Tendsto (fun n : ℕ => budget m/√(log (n+1 : ℕ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp log_rank_limit)

theorem from_bounds {f : ℕ → ℝ} {x : ℝ} (m : ℕ)
    (h : ∀ n : ℕ, 56 ≤ log (n+1 : ℕ) →
      x - budget m/√(log (n+1 : ℕ)) ≤ f n ∧ f n ≤ x + budget m/√(log (n+1 : ℕ))) :
    Tendsto f atTop (𝓝 x) := by
  have hl : Tendsto (fun n : ℕ => x - budget m/√(log (n+1 : ℕ))) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds (x:=x) |>.sub (error_limit m)
  have hu : Tendsto (fun n : ℕ => x + budget m/√(log (n+1 : ℕ))) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds (x:=x) |>.add (error_limit m)
  have he := log_rank_limit.eventually (eventually_ge_atTop 56)
  exact hl.squeeze' hu (he.mono fun i hi => (h i hi).1) (he.mono fun i hi => (h i hi).2)

/-- Rank n+1 runs through all positive ranks, so no convention at rank zero is needed. -/
theorem entropy_limits [NeZero m] (r p : Spectrum m) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*best (n+1) r p) atTop (𝓝 (π*gap r p)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*cost (sine (n+1)) r p) atTop (𝓝 (π*gap r p)) := by
  constructor <;> apply from_bounds m <;> intro n h
  · obtain ⟨a,b,c⟩ := uniform_entropy_estimate m (n+1) h r p
    exact ⟨a,b.trans c⟩
  · obtain ⟨a,b,c⟩ := uniform_entropy_estimate m (n+1) h r p
    exact ⟨a.trans b,c⟩

theorem borrowing_limits [NeZero m] (p : Spectrum m) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*best (n+1) (purePair m) p) atTop (𝓝 (π*entropy p)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*cost (sine (n+1)) (purePair m) p)
      atTop (𝓝 (π*entropy p)) := by
  simpa only [gap_pure] using entropy_limits (purePair m) p

end Borrowing
