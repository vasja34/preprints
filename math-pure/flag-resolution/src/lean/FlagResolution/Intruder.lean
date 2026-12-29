module

public import FlagResolution.Optimal

/-! # Moving a vanishing fraction of the mass to the initial interval -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Filter Topology Finset Set Real

def displaced (n : ℕ) (t : ℝ) (i : ℕ) :=
  if i = 0 then 0 else t*I+(1-t)*(i*ideal n)
def skew (n : ℕ) (t : ℝ) (i : ℕ) := quantile (displaced n t i)
def deviation (v : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), |amount v n i - ideal n|

variable {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1)
include h
theorem range_skew {n i : ℕ} (l : i ≤ n) : displaced n t i ∈ Ico 0 I := by
  unfold displaced
  split
  · exact ⟨le_rfl,calibration_pos⟩
  have m := inside_equal l
  have z := sub_pos.mpr h.2
  exact ⟨add_nonneg (mul_pos h.1 calibration_pos).le (mul_nonneg z.le m.1),by
    linarith [mul_lt_mul_of_pos_left m.2 z]⟩

theorem skew_mesh (n : ℕ) : Mesh (skew n t) n := by
  apply grid_of_coordinates (displaced n t) (by simp [displaced]) (fun _ => range_skew h)
  intro i _
  rw [displaced,displaced,ite_eq_right (Nat.succ_ne_zero i)]
  have l := mul_pos (sub_pos.mpr h.2) (ideal_pos n)
  push_cast
  split
  · rename_i e
    subst i
    simp
    linarith [mul_pos h.1 calibration_pos]
  · linarith

theorem skew_edge {n i : ℕ} (l : i ≤ n+1) :
    edge (skew n t) n i = displaced n t i := by
  rcases l.eq_or_lt with e | e
  · rw [e,finish,displaced,ite_eq_right (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one]
    change I = t*I+(1-t)*(size n*ideal n)
    rw [ideal_scale]
    ring
  rw [edge,ite_eq_left (Nat.le_of_lt_succ e)]
  exact (quantile_spec (range_skew h (Nat.le_of_lt_succ e))).2

theorem skew_first (n : ℕ) :
    amount (skew n t) n 0 - ideal n = n*t*ideal n := by
  rw [amount,skew_edge h (by omega),skew_edge h (by omega)]
  simp [displaced]
  have u := congrArg (fun x => t*x) (ideal_scale n)
  unfold size at u
  linarith

theorem skew_rest {i n : ℕ} (l : i ∈ range n) :
    amount (skew n t) n (i+1) - ideal n = -(t*ideal n) := by
  have := mem_range.mp l
  rw [amount,skew_edge h (by omega),skew_edge h (by omega)]
  simp [displaced]
  ring

theorem skew_l1 (n : ℕ) : deviation (skew n t) n ≤ 2*I*t := by
  rw [deviation,sum_range_succ',skew_first h]
  have p := h.1
  have j := ideal_pos n
  rw [sum_congr (s₂ := range n) rfl (g := fun _ => t*ideal n)
    (fun i hi => by rw [skew_rest h hi,abs_neg,abs_of_pos (mul_pos p j)]),
    sum_const,card_range,nsmul_eq_mul,abs_of_nonneg (by positivity)]
  have u := congrArg (fun x => t*x) (ideal_scale n)
  unfold size at u
  linarith [mul_pos p j]

theorem skew_l2 (n : ℕ) : dispersion (skew n t) n = I^2 * (n*t^2) := by
  rw [dispersion,sum_range_succ',skew_first h]
  rw [sum_congr (s₂ := range n) rfl (g := fun _ => (t*ideal n)^2)
    (fun i hi => by rw [skew_rest h hi,neg_sq]),sum_const,card_range,nsmul_eq_mul]
  conv_rhs => rw [← ideal_scale n]
  unfold size
  ring

end FlagResolution.Design
