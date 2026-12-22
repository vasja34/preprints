module

public import Borrowing.Compact

@[expose] public section

/-! Coefficients for the two overlap conventions. -/
noncomputable section
namespace Borrowing
open Real Filter Topology
variable {m n : ℕ}

def bestOverlap (n : ℕ) (r p : Spectrum m) := 1 - best n r p ^ 2/2

theorem overlap_maximum [NeZero n] (r p : Spectrum m) :
    IsGreatest (Set.range fun w : Catalyst n => overlap w r p) (bestOverlap n r p) := by
  unfold bestOverlap
  constructor
  · obtain ⟨w,he⟩ := best_attained (n:=n) r p
    exact ⟨w,by linarith only [overlap_cost w r p,congrArg (fun a : ℝ => a^2) he]⟩
  · rintro _ ⟨w,rfl⟩
    change overlap w r p ≤ _
    linarith only [overlap_cost w r p,pow_le_pow_left₀ (best_nonneg r p) (best_le w r p) 2]

theorem overlap_limits {f d : ℕ → ℝ} {g : ℝ} (he : ∀ n, 2*(1-f n) = d n^2)
    (h : Tendsto (fun n : ℕ => log (n+1 : ℕ) * d n) atTop (𝓝 (π*g))) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-f n)) atTop (𝓝 (π^2*g^2/2)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-f n^2)) atTop (𝓝 (π^2*g^2)) := by
  have hd : Tendsto d atTop (𝓝 0) := by
    apply (h.div_atTop log_rank_limit).congr'
    filter_upwards [log_rank_limit.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ (ne_of_gt hn)
  have hf : Tendsto f atTop (𝓝 1) := by
    have hf' := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hd.pow 2).div_const 2)
    norm_num at hf'
    apply hf'.congr
    intro n
    linarith only [he n]
  have h1 := (h.pow 2).div_const 2
  rw [mul_pow] at h1
  have hv : Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-f n)) atTop (𝓝 (π^2*g^2/2)) := by
    apply h1.congr
    intro n
    simp only [mul_pow,← he n]
    ring
  refine ⟨hv,?_⟩
  have h2 := hv.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add hf)
  rw [show π^2*g^2/2 * (1+1) = π^2*g^2 by ring] at h2
  apply h2.congr
  intro n
  ring

theorem optimal_loss [NeZero m] (r p : Spectrum m) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-bestOverlap (n+1) r p))
      atTop (𝓝 (π^2 * gap r p ^ 2 / 2)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-bestOverlap (n+1) r p ^ 2))
      atTop (𝓝 (π^2 * gap r p ^ 2)) :=
  overlap_limits (fun _ => by unfold bestOverlap; ring) (entropy_limits r p).1

theorem sine_loss [NeZero m] (r p : Spectrum m) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-overlap (sine (n+1)) r p))
      atTop (𝓝 (π^2 * gap r p ^ 2 / 2)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)^2 * (1-overlap (sine (n+1)) r p ^ 2))
      atTop (𝓝 (π^2 * gap r p ^ 2)) :=
  overlap_limits (fun _ => overlap_cost _ r p) (entropy_limits r p).2

theorem matched_entropy_loss [NeZero m] [NeZero n] (hl : 56 ≤ log n)
    (r p : Spectrum m) (he : entropy r = entropy p) :
    2 * log n ^ 3 * (1-overlap (sine n) r p) ≤ upperBudget m ^ 2 := by
  have h := entropy_upper m n hl r p
  rw [gap,he,sub_self,abs_zero,mul_zero,zero_add,le_div_iff₀
    (sqrt_pos_of_pos (by linarith : 0 < log n))] at h
  have ht := sq_le_sq₀ (mul_nonneg (mul_nonneg (by linarith : 0 ≤ log n)
    (cost_nonneg (sine n) r p)) (sqrt_nonneg (log n))) (upper_budget_nonneg m)
  have hv := ht.mpr h
  simp only [mul_pow,sq_sqrt (show 0 ≤ log n by linarith),← overlap_cost] at hv
  linarith only [hv]

end Borrowing
