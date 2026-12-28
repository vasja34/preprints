module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace DimensionTables

/-- The reverse index in a block sum is i = n-j-1. -/
theorem pascal_sum (N k : ℕ) :
    ∑ i ∈ Finset.range N, i.choose k = N.choose (k+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ]
    exact Nat.add_comm _ _

theorem twice_pascal (N k : ℕ) :
    ∑ i ∈ Finset.range N, (N-i)*i.choose k = (N+1).choose (k+2) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ i ∈ Finset.range N,(N+1-i)*i.choose k) =
        (∑ i ∈ Finset.range N,(N-i)*i.choose k) + ∑ i ∈ Finset.range N,i.choose k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have := Finset.mem_range.mp hi
      rw [show N+1-i=N-i+1 by omega,add_mul,one_mul]
    rw [h,ih,pascal_sum,Nat.choose_succ_succ (N+1) (k+1),Nat.choose_succ_succ N k]
    simp only [Nat.add_sub_cancel_left, one_mul,Nat.succ_eq_add_one]
    ac_rfl

def extraLines (n h k : ℕ) := ∑ i ∈ Finset.range (n-k), i.choose (h-2)

def hyperMeet (n h k : ℕ) :=
  ∑ i ∈ Finset.range (n-k-1), (n-k-1-i)*i.choose (n-h-2)

theorem span_increment {n h : ℕ} (hh : 2 ≤ h) (k : ℕ) :
    extraLines n h k = (n-k).choose (h-1) := by
  rw [extraLines,pascal_sum,show h-2+1=h-1 by omega]

theorem common_increment {n h k : ℕ} (hh : h+2 ≤ n) (hk : k ≤ n) :
    hyperMeet n h k = (n-k).choose (n-h) := by
  rcases eq_or_lt_of_le hk with rfl|hkn
  · simp [hyperMeet, Nat.choose_eq_zero_of_lt (show 0 < k-h by omega)]
  rw [hyperMeet, twice_pascal,show n-k-1+1=n-k by omega,
    show n-h-2+2=n-h by omega]

def singleton (n h : ℕ) :=
  extraLines n h 3 + (∑ i ∈ Finset.range (n-3), i.choose (n-h-2)) + hyperMeet n h 2

theorem singleton_count {n h : ℕ} (h0 : 2 ≤ h) (h1 : h+2 ≤ n) :
    singleton n h = (n-1).choose (h-1) := by
  rw [singleton,span_increment h0,pascal_sum,common_increment h1 (by omega)]
  rw [Nat.choose_symm_of_eq_add (show n-3 = (n-h-2+1) + (h-2) by omega),
    Nat.choose_symm_of_eq_add (show n-2 = (n-h) + (h-2) by omega)]
  have e1 := Nat.choose_succ_succ (n-3) (h-2)
  have e2 := Nat.choose_succ_succ (n-2) (h-2)
  rw [show (n-3).succ = n-2 by omega,show (h-2).succ = h-1 by omega] at e1
  rw [show (n-2).succ = n-1 by omega,show (h-2).succ = h-1 by omega] at e2
  omega

def joined (n h k : ℕ) := n.choose h - (n-k).choose h

theorem coordinate_step {n h k : ℕ} (h0 : 1 ≤ h) (hk : k+1 ≤ n) :
    joined n h (k+1) = joined n h k + (n-(k+1)).choose (h-1) := by
  have pascal := Nat.choose_succ_succ (n-(k+1)) (h-1)
  rw [show (n-(k+1)).succ = n-k by omega, show (h-1).succ=h by omega] at pascal
  have le := Nat.choose_le_choose h (Nat.sub_le n k)
  unfold joined
  omega

/-- Once the line and hyperplane dimensions are supplied, all labelled
    span counts agree. The pair identity is the dimension formula. -/
theorem identical_joins {n h : ℕ} (h0 : 2 ≤ h) (h1 : h+2 ≤ n)
    (V : ℕ → ℕ) (one : V 1 = singleton n h)
    (two : V 2 + hyperMeet n h 2 = 2*V 1)
    (rest : ∀ k, 2 ≤ k → k < n → V (k+1) = V k + extraLines n h (k+1))
    {k : ℕ} (hk : 1 ≤ k) (kn : k ≤ n) : V k = joined n h k := by
  rw [singleton_count h0 h1] at one
  have first : V 1 = joined n h 1 := by
    rw [coordinate_step (k := 0) (by omega) (by omega),one]
    simp [joined]
  have pair : V 2 = joined n h 2 := by
    rw [common_increment h1 (by omega),
        Nat.choose_symm_of_eq_add (show n-2 = (n-h)+(h-2) by omega)] at two
    rw [coordinate_step (k := 1) (by omega) (by omega)]
    have s := Nat.choose_succ_succ (n-2) (h-2)
    rw [show (n-2).succ=n-1 by omega,show (h-2).succ=h-1 by omega] at s
    change V 2 = joined n h 1 + (n-2).choose (h-1)
    omega
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _|k
    · exact first
    rcases k with _|k
    · exact pair
    rw [rest _ (by omega) kn,ih (by omega) (by omega),span_increment h0,
      coordinate_step (by omega) kn]

theorem energy_of_unit_block {e d t u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (hud : u ≤ d) : (e/d - t)*u ≤ max (e-t*d) 0 := by
  by_cases h : 0 ≤ e/d - t
  · have m := mul_le_mul_of_nonneg_left hud h
    rw [sub_mul _ _ d,div_mul_cancel₀ _ hd.ne'] at m
    exact m.trans (le_max_left _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hu).trans (le_max_right _ _)

end DimensionTables
