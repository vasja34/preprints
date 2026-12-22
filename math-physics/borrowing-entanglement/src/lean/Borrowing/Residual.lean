module

public import Borrowing.Energy
public import Borrowing.Endpoints
public import Borrowing.Tail
public import Borrowing.Euclidean

@[expose] public section

/-! Convert the positional expansion into a norm bound with a uniform remainder. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

/-- Zero extension in the rank coordinate. -/
def padded (n m : ℕ) (f : ℕ → ℝ) (k : Fin (n*m)) : ℝ :=
  if k.val < n then f k.val else 0

def centerLine (n m : ℕ) :=
  padded n m (fun i => sample (frequency n) (rankX i))

def tangentLine (n m : ℕ) :=
  padded n m (fun i => slope (frequency n) (rankT i) / √(rankX i))

def residue (p : Spectrum m) (k : Fin (n*m)) :=
  sorted (mixture n p) k - centerLine n m k + entropy p * tangentLine n m k

theorem sum_padded [NeZero m] (f : ℕ → ℝ) :
    ∑ k : Fin (n*m), (padded n m f k)^2 = ∑ i ∈ range n, f i^2 := by
  have h : n ≤ n*m := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne m))
  let g := fun i => (if i < n then f i else 0)^2
  change ∑ k : Fin (n*m), g k.val = _
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico g h]
  have htail : ∑ i ∈ Ico n (n*m), g i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [g,not_lt.mpr (mem_Ico.mp hi).1]
  rw [htail, add_zero]
  exact sum_congr rfl fun i hi => by simp [g,mem_range.mp hi]

theorem length_tangent [NeZero m] :
    lengthOf (tangentLine n m) = √(derivativeEnergy n) := by
  unfold lengthOf tangentLine derivativeEnergy
  rw [sum_padded]
  congr 1
  exact sum_congr rfl fun i _ => by rw [div_pow, sq_sqrt (rank_pos i).le]

theorem residue_inside (p : Spectrum m) (k : Fin (n*m)) (h : k.val < n) :
    residue p k ^ 2 ≤ rankConstant m ^ 2 * edgeMass n k.val := by
  have hk : slot k ≤ n := by unfold slot; exact_mod_cast h
  have hp := slot_pos k
  have hw := wave_nonneg (freq_pos n) (log_nonneg (slot_one k)) (argument_le hp hk)
  have hh := sorted_position p k hk
  dsimp only at hh
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,div_pow, le_div_iff₀ (by positivity)] at hh'
  have hr : √(slot k) * residue p k =
      scaled p k - wave (frequency n) (log (slot k)) + entropy p*slope (frequency n) (log (slot k)) := by
    unfold residue centerLine tangentLine padded
    simp only [ite_eq_left h, sample, scaled]
    change √(slot k) * (sorted _ k - wave _ (log (slot k))/√(slot k) +
      entropy p*(slope _ (log (slot k))/√(slot k))) = _
    have := sqrt_pos.mpr hp
    field_simp
  rw [← hr, mul_pow, sq_sqrt hp.le] at hh'
  change residue p k ^ 2 ≤ rankConstant m ^ 2 *
    (1/((1+wave (frequency n) (log (slot k)))^2*slot k))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hh']

theorem residue_outside [NeZero m] (p : Spectrum m) (k : Fin (n*m)) (h : n ≤ k.val) :
    residue p k ^ 2 ≤ rankConstant m ^ 2 * (1/rankX k.val) := by
  have hk : (n:ℝ) < slot k := by unfold slot; exact_mod_cast (Nat.lt_succ_of_le h)
  have hb := pow_le_pow_left₀ (scaled_nonneg p k) (tail_le_card p k hk) 2
  rw [scaled,mul_pow,sq_sqrt (slot_pos k).le] at hb
  simp only [residue,centerLine,tangentLine,padded,ite_eq_right (not_lt.mpr h),
    mul_zero,sub_zero,add_zero]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (rank_pos _),mul_comm _ (rankX k.val)]
  exact hb

theorem outside_weight [NeZero n] (n' : ℕ) :
    ∑ i ∈ Ico n (n*n'), 1/rankX i ≤ (n':ℝ) := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := sum_le_card_nsmul (Ico n (n*n')) (fun i => 1/rankX i) (1/n)
    (by
      intro i hi
      have h : (n:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      exact one_div_le_one_div_of_le hn (h.trans (by simp [rankX])))
  refine h.trans ?_
  rw [Nat.card_Ico,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hn,mul_comm (n':ℝ)]
  exact_mod_cast Nat.sub_le (n*n') n

def errorBudget (m : ℕ) := √(rankConstant m ^ 2 * (32+(m:ℝ)))

theorem residue_bound [NeZero m] [NeZero n] (p : Spectrum m) :
    lengthOf (residue (n:=n) p) ≤ errorBudget m := by
  let f := fun i => if i < n then edgeMass n i else 1/rankX i
  have h : n ≤ n*m := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne m))
  have hs : ∑ i ∈ range (n*m), f i ≤ 32+(m:ℝ) := by
    rw [← sum_range_add_sum_Ico f h]
    apply add_le_add
    · refine le_trans (le_of_eq ?_) (edge_sum n)
      exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    · refine le_trans (le_of_eq ?_) (outside_weight (n:=n) m)
      exact sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
  apply length_bound
  rw [← Fin.sum_univ_eq_sum_range] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  split
  · exact residue_inside _ _ (by assumption)
  · exact residue_outside _ _ (by omega)

end Borrowing
