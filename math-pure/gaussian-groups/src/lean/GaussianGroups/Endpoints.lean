module

public import GaussianGroups.Counts

@[expose] public section
noncomputable section
namespace GaussianGroups

/-- Truncated inclusion-exclusion at a deterministic integer count. -/
def bonf (K r : ℕ) := ∑ j ∈ Finset.range (r+1), (-1:ℝ)^j * K.choose j

def remainder (K r : ℕ) : ℝ :=
  match K with
  | 0 => 0
  | m+1 => m.choose r

theorem exact_remainder (K r : ℕ) :
    (if K=0 then 1 else 0 : ℝ) = bonf K r + (-1:ℝ)^(r+1) * remainder K r := by
  cases K with
  | zero =>
    have h : bonf 0 r = 1 := by
      unfold bonf
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos r))]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
        simp
    simp [h,remainder]
  | succ k =>
    have h : bonf (k+1) r = (-1:ℝ)^r * k.choose r := by
      have p := congrArg (fun z : ℤ => (z:ℝ))
        (Int.alternating_sum_range_choose_eq_choose (n := k) (m := r))
      push_cast at p
      exact p
    rw [h, remainder, pow_succ, ite_eq_right (Nat.succ_ne_zero k)]
    ring

theorem remainder_bounds {n K : ℕ} (hn : 0 < n) (hK : K ≤ n) (r : ℕ) :
    ((r:ℝ)+1)/n * K.choose (r+1) ≤ remainder K r ∧
      remainder K r ≤ (K.choose (r+1) : ℝ) := by
  cases K with
  | zero => simp [remainder]
  | succ k =>
    rw [remainder]
    refine ⟨?_,by rw [Nat.choose_succ_succ']; simp⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm,mul_comm _ (n:ℝ)]
    exact_mod_cast (Nat.add_one_mul_choose_eq k r).symm.le.trans
      (Nat.mul_le_mul_right (k.choose r) hK)

/-- An arbitrary law on counts, via a finite sample space. No independence
    beyond the h supplied binomial moments is required. Here h = r+1. -/
theorem zero_interval {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (K : ι → ℕ) (bound : ∀ i, K i ≤ n) (w : ι → ℝ) (pos : ∀ i, 0 ≤ w i)
    (c : ℕ → ℝ) (r : ℕ)
    (moments : ∀ j ≤ r+1, ∑ i, w i * (K i).choose j = c j) :
    ∃ R : ℝ, ((r:ℝ)+1)/n*c (r+1) ≤ R ∧ R ≤ c (r+1) ∧
      (∑ i, w i * (if K i=0 then 1 else 0 : ℝ)) =
      (∑ j ∈ Finset.range (r+1), (-1:ℝ)^j*c j) + (-1:ℝ)^(r+1)*R := by
  refine ⟨∑ i, w i*remainder (K i) r,?_,?_,?_⟩
  · rw [←moments (r+1) le_rfl,Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (remainder_bounds hn (bound i) r).1 (pos i)
  · rw [←moments (r+1) le_rfl]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (remainder_bounds hn (bound i) r).2 (pos i)
  · have e : ∑ i, w i*bonf (K i) r =
        ∑ j ∈ Finset.range (r+1), (-1:ℝ)^j*c j := by
      unfold bonf
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [←moments j (Finset.mem_range.mp hj).le,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [fun i => exact_remainder (K i) r, mul_add,Finset.sum_add_distrib,e]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem early_support {K r : ℕ} (small : K ≤ r+1) :
    remainder K r = K.choose (r+1) := by
  cases K with
  | zero => simp [remainder]
  | succ k =>
    rw [remainder]
    rcases lt_or_eq_of_le (Nat.succ_le_succ_iff.mp small) with h|h
    · rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ h)]
    simp [h]

theorem late_support {K n r : ℕ} (hn : 0 < n) (small : K ≤ r ∨ K = n) :
    remainder K r = ((r:ℝ)+1)/n * K.choose (r+1) := by
  rcases small with h|rfl
  · rw [early_support (h.trans (Nat.le_succ _)),Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h)]
    simp
  cases K with
  | zero => omega
  | succ k =>
    rw [remainder,div_mul_eq_mul_div, eq_div_iff (by positivity),mul_comm, mul_comm ((r:ℝ)+1)]
    exact_mod_cast Nat.add_one_mul_choose_eq k r

end GaussianGroups
