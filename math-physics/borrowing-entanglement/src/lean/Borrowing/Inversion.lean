module

public import Borrowing.Minimax
public import Borrowing.Equality

@[expose] public section

/-! Invert the worst-case error at integer budgets. Monotonicity is unnecessary. -/
noncomputable section
namespace Borrowing
open Real Filter Topology
variable {m n : ℕ} {f : ℕ → ℝ} {x e : ℝ}

def leastSlot (f : ℕ → ℝ) (e : ℝ) := sInf {k | f k ≤ e}

theorem rank_feasible (h : Tendsto (fun k : ℕ => log (k+1 : ℕ)*f k) atTop (𝓝 x))
    (he : 0 < e) : f (leastSlot f e) ≤ e := by
  have hf : Tendsto f atTop (𝓝 0) := by
    apply (h.div_atTop log_rank_limit).congr'
    filter_upwards [log_rank_limit.eventually (eventually_gt_atTop 0)] with k hk
    exact mul_div_cancel_left₀ _ (ne_of_gt hk)
  obtain ⟨k,hk⟩ := (hf.eventually (eventually_lt_nhds he)).exists
  exact Nat.sInf_mem (s:={j | f j ≤ e}) ⟨k,hk.le⟩

theorem first_feasible (h : Tendsto (fun k : ℕ => log (k+1 : ℕ)*f k) atTop (𝓝 x))
    (he : 0 < e) : IsLeast {k | f k ≤ e} (leastSlot f e) :=
  ⟨rank_feasible h he,fun _ hk => Nat.sInf_le hk⟩

theorem slot_limit (h : Tendsto (fun k : ℕ => log (k+1 : ℕ)*f k) atTop (𝓝 x))
    (hp : ∀ k, 0 < f k) : Tendsto (leastSlot f) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro n
  have ha : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k ∈ Set.Iic n, e < f k :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ =>
      (eventually_lt_nhds (hp k)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ha,eventually_mem_nhdsWithin] with e he he'
  by_contra! ht
  exact (he _ ht.le).not_ge (rank_feasible h he')

theorem slot_log_step {k : ℕ} (hk : 1 ≤ k) : log (k+1 : ℕ) ≤ log (k-1+1 : ℕ) + log 2 := by
  rw [Nat.sub_add_cancel hk,← log_mul (by positivity : (k:ℝ) ≠ 0) (by norm_num)]
  apply log_le_log (by positivity)
  have ha : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

theorem invert_cost (h : Tendsto (fun k : ℕ => log (k+1 : ℕ)*f k) atTop (𝓝 x))
    (hp : ∀ k, 0 < f k) : Tendsto (fun e => e * log (leastSlot f e + 1 : ℕ)) (𝓝[>] 0) (𝓝 x) := by
  have hl := slot_limit h hp
  have ha := h.comp hl
  have hb := h.comp ((tendsto_sub_atTop_nat 1).comp hl)
  have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc := hb.add (hi.mul_const (log 2))
  rw [zero_mul,add_zero] at hc
  apply ha.squeeze' hc
  · filter_upwards [eventually_mem_nhdsWithin] with e he
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left (rank_feasible h he)
      (log_nonneg (by exact_mod_cast Nat.succ_pos (leastSlot f e)))
  · filter_upwards [eventually_mem_nhdsWithin,hl.eventually (eventually_ge_atTop 1)] with e he hk
    have hf : e ≤ f (leastSlot f e-1) := by
      by_contra! ht
      have ha := (first_feasible h he).2 (show leastSlot f e-1 ∈ {k | f k ≤ e} from ht.le)
      omega
    apply (mul_le_mul_of_nonneg_left (slot_log_step hk) (le_of_lt he)).trans
    simp only [Function.comp_apply,mul_add]
    apply add_le_add_left
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hf
      (log_nonneg (by exact_mod_cast Nat.succ_pos (leastSlot f e-1)))

theorem positive_borrow [NeZero m] [NeZero n] (hm : 1 < m) : 0 < borrowGame m n := by
  have h : 0 < best n (purePair m) (uniform m) := by
    apply lt_of_le_of_ne (best_nonneg _ _)
    intro he
    have he' := (best_zero_iff _ _).mp he.symm
    have ht : entropy (purePair m) = entropy (uniform m) := by
      unfold entropy
      rw [← sum_sorted (purePair m) (fun x => x*(-log x)),he',sum_sorted (uniform m) (fun x => x*(-log x))]
    rw [pure_entropy,uniform_entropy] at ht
    exact (log_pos (show (1:ℝ) < m by exact_mod_cast hm)).ne ht
  exact h.trans_le (le_ciInf (f:=fun w : Catalyst n => worst w (fun _ => purePair m) id)
    fun w => (best_le w _ _).trans (cost_le_worst w (fun _ => purePair m) id (uniform m)))

def requiredRank (m : ℕ) [NeZero m] (e : ℝ) := leastSlot (fun k => borrowGame m (k+1)) e + 1

theorem rank_prescription (m : ℕ) [NeZero m] (hm : 1 < m) :
    Tendsto (fun e => e*log (requiredRank m e)) (𝓝[>] 0) (𝓝 (π*log m)) :=
  invert_cost (minimax_limits m).1 (fun _ => positive_borrow hm)

end Borrowing
