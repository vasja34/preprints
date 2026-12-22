module

public import Borrowing.RawCopies
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Partition the q-ary tree, keeping the loop at the root separate. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {q j k i : ℕ}

def treeLevel (q : ℕ) : ℕ → Finset ℕ
  | 0 => range 1
  | j+1 => Ico (q^j) (q^(j+1))

def depth (q i : ℕ) := if i = 0 then 0 else Nat.log q i+1

theorem depth_level (hi : i ∈ treeLevel q j) : depth q i = j := by
  cases j with
  | zero =>
    simp [treeLevel] at hi
    simp [hi,depth]
  | succ j =>
    obtain ⟨h,g⟩ := mem_Ico.mp hi
    have h0 : i ≠ 0 := by
      rintro rfl
      cases q with
      | zero => simp at g
      | succ q => exact not_lt_of_ge h (by positivity)
    rw [depth,ite_eq_right h0,Nat.log_eq_of_pow_le_of_lt_pow h g]

theorem level_depth (hq : 1 < q) (i : ℕ) : i ∈ treeLevel q (depth q i) := by
  by_cases hi : i = 0
  · simp [depth,hi,treeLevel]
  rw [depth,ite_eq_right hi,treeLevel]
  exact mem_Ico.mpr ⟨Nat.pow_log_le_self q hi,Nat.lt_pow_succ_log_self hq i⟩

theorem level_range (_hq : 1 < q) (hi : i ∈ treeLevel q j) : i < q^j := by
  cases j with
  | zero => simpa [treeLevel] using hi
  | succ j => exact (mem_Ico.mp hi).2

theorem depth_bound (hq : 1 < q) (hi : i < q^k) : depth q i ≤ k := by
  by_cases h : i = 0
  · simp [h,depth]
  rw [depth,ite_eq_right h]
  exact Nat.lt_of_not_ge fun ht =>
    (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < q) ht).trans
      (Nat.pow_log_le_self q h))) hi

theorem parent_level (hq : 1 < q) (hi : i ∈ treeLevel q (j+1)) : i/q ∈ treeLevel q j := by
  have h : 0 < q := by omega
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  rw [pow_succ] at b
  cases j with
  | zero => exact mem_range.mpr ((Nat.div_lt_iff_lt_mul h).mpr b)
  | succ j =>
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le h).mpr (by rwa [← pow_succ]),
      (Nat.div_lt_iff_lt_mul h).mpr b⟩

theorem sum_levels (hq : 1 < q) (k : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ range (q^k), u i = u 0 + ∑ j ∈ range k, ∑ i ∈ treeLevel q (j+1), u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ _ k,← add_assoc,← ih,treeLevel,sum_range_add_sum_Ico u
      (Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ k))]

theorem level_size (_hq : 1 < q) (j : ℕ) :
    (treeLevel q (j+1)).card = q^j*(q-1) := by
  rw [treeLevel,Nat.card_Ico,pow_succ,Nat.mul_sub,mul_one]

theorem size_pos (hq : 1 < q) (j : ℕ) : 0 < (treeLevel q j).card := by
  cases j with
  | zero => simp [treeLevel]
  | succ j => rw [level_size hq]; exact Nat.mul_pos (by positivity) (by omega)

def children (q j : ℕ) := if j = 0 then q-1 else q

theorem child_count (hq : 1 < q) (j : ℕ) :
    (treeLevel q (j+1)).card = (treeLevel q j).card * children q j := by
  cases j with
  | zero => rw [level_size hq]; simp [treeLevel,children]
  | succ j => rw [level_size hq,level_size hq]; simp [children,pow_succ]; ring

theorem sum_parents (hq : 1 < q) (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n*q), u (i/q) = (q:ℝ) * ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (i) (hi : i ∈ range q) : u ((n*q+i)/q) = u n := by
      rw [mul_comm n,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (mem_range.mp hi),add_zero]
    rw [Nat.succ_mul,sum_range_add,ih,sum_congr rfl he,sum_range_succ _ n,
      sum_const,card_range,nsmul_eq_mul,mul_add]

theorem sum_parent_level (hq : 1 < q) (u : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ treeLevel q (j+1), u (i/q) = (children q j:ℝ) * ∑ i ∈ treeLevel q j, u i := by
  cases j with
  | zero =>
    have he (i) (hi : i ∈ treeLevel q 1) : u (i/q) = u 0 := by
      rw [Nat.div_eq_of_lt (by simpa using level_range hq hi)]
    rw [sum_congr rfl he,sum_const,level_size hq]
    simp [children,treeLevel]
  | succ j =>
    have h : 0 < q := by omega
    rw [treeLevel,treeLevel,sum_Ico_eq_sub _ (Nat.pow_le_pow_right h (Nat.le_succ _)),
      sum_Ico_eq_sub _ (Nat.pow_le_pow_right h (Nat.le_succ _)),
      pow_succ q (j+1),sum_parents hq,pow_succ q j,sum_parents hq]
    simp [children,mul_sub]

end Borrowing
