module

public import Survival.Ranks

@[expose] public section
noncomputable section
namespace Survival

def bottom (a d q : ℝ) := max 0 (a+d-q)

def middle (a d q : ℝ) := (bottom a d q + min a d)/2

theorem total_in_range {a d q r e c : ℝ} (nonneg : 0 ≤ r)
    (source : r ≤ a) (host : r ≤ d) (image : d = e + r)
    (missing : e ≤ c) (charge : q = a+c) :
    bottom a d q ≤ r ∧ r ≤ min a d :=
  ⟨max_le nonneg (by linarith),le_min source host⟩

theorem width (a d q : ℝ) : min a d - bottom a d q ≤ q/2 := by
  have l : 0 ≤ bottom a d q := le_max_left _ _
  have u : a+d-q ≤ bottom a d q := le_max_right _ _
  linarith [min_le_left a d,min_le_right a d]

theorem centre_bound {l r u : ℝ} (h : l ≤ r) (g : r ≤ u) :
    |r-(l+u)/2| ≤ (u-l)/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem total_quarter {a d q r : ℝ} (l : bottom a d q ≤ r) (u : r ≤ min a d) :
    |r-middle a d q| ≤ q/4 := by
  unfold middle
  linarith [width a d q, centre_bound l u]

theorem two_endpoints (x y a : ℝ) : |x-y|/2 ≤ max |x-a| |y-a| := by
  have t := abs_sub_le x a y
  rw [abs_sub_comm a y] at t
  linarith [le_max_left |x-a| |y-a|, le_max_right |x-a| |y-a|]

theorem same_total (a q : ℝ) (ha : 0 ≤ a) (hq : a ≤ q) :
    bottom a q q = min a q := by
  rw [bottom,add_sub_cancel_right,max_eq_right ha,min_eq_left hq]

theorem room_at_half (a : ℝ) :
    min a a - bottom a a (2*a) = a := by
  rw [bottom,show a+a-2*a = 0 by ring,max_self,min_self,sub_zero]

theorem sum_control {ι : Type*} (cost err : ι → ℝ)
    (C : ℝ) (h : HasSum cost C) (k : ℝ)
    (le : ∀ i, |err i| ≤ cost i/k) :
    Summable (fun i => |err i|) ∧ (∑' i, |err i|) ≤ C/k := by
  have summed := h.div_const k
  have s := Summable.of_nonneg_of_le (fun i => abs_nonneg (err i)) le summed.summable
  exact ⟨s, (s.tsum_le_tsum le summed.summable).trans_eq summed.tsum_eq⟩

end Survival
