module

public import HiddenDimension.Geometry

@[expose] public section

/- All dimensions in this file are integers, before division by the ambient dimension. -/
namespace FlagRanks
open Module Finset

theorem horizontal (t : ℕ → ℕ → ℤ) (i j : ℕ) :
    ∑ b ∈ range j, cell t i b = t i j - t (i+1) j - (t i 0 - t (i+1) 0) :=
  sum_range_sub (fun b => t i b - t (i+1) b) j

theorem vertical (t : ℕ → ℕ → ℤ) (i j : ℕ) :
    ∑ a ∈ range i, cell t a j = t 0 (j+1) - t 0 j - (t i (j+1) - t i j) := by
  have h := sum_range_sub' (fun a => t a (j+1) - t a j) i
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  unfold cell
  omega

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
   {n : ℕ} {A B C : ℕ → Submodule K V}

theorem recover (h : Exact n A B C) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    ∑ a ∈ Ico i j, ∑ b ∈ range j, cell (table A B C) a b = table A B C i j := by
  have row (a : ℕ) (ha : a ∈ Ico i j) :
      ∑ b ∈ range j, cell (table A B C) a b =
        table A B C a j - table A B C (a+1) j := by
    have u := (Finset.mem_Ico.mp ha).2
    rw [horizontal, table_vanish h a 0 (by omega) (by omega),
      table_vanish h (a+1) 0 (by omega) (by omega)]
    omega
  rw [sum_congr rfl row, sum_Ico_eq_sub _ hij,
    sum_range_sub' (fun a => table A B C a j) j,
    sum_range_sub' (fun a => table A B C a j) i, table_vanish h j j le_rfl hj]
  omega

theorem diagonal (h : Exact n A B C) (i : ℕ) (hi : i < n) :
    cell (table A B C) i i = table A B C i (i+1) := by
  unfold cell
  rw [table_vanish h (i+1) (i+1) le_rfl hi, table_vanish h i i le_rfl (by omega),
     table_vanish h (i+1) i (by omega) hi]
  omega

theorem row_total (h : Exact n A B C) (i : ℕ) (hi : i < n) :
    ∑ j ∈ range n, cell (table A B C) i j = rank (C i) - rank (C (i+1)) := by
  rw [horizontal, terminal_column h, terminal_column h,
    table_vanish h i 0 (by omega) (by omega), table_vanish h (i+1) 0 (by omega) hi]
  omega

theorem col_total (h : Exact n A B C) (j : ℕ) (hj : j < n) :
    ∑ i ∈ range n, cell (table A B C) i j =
       table A B C 0 (j+1) - table A B C 0 j := by
  rw [vertical, table_vanish h n (j+1) hj le_rfl, table_vanish h n j (by omega) le_rfl]
  omega

variable [FiniteDimensional K V]

theorem col_capacity (h : Exact n A B C) (j : ℕ) (hj : j < n) :
    ∑ i ∈ range n, cell (table A B C) i j ≤ 2 * ∑ b ∈ range n, cell (table A B C) j b := by
  rw [col_total h j hj, row_total h j hj]
  have a := h.1 (Nat.le_succ j)
  have b := h.2.1 (Nat.le_succ j)
  have c : C 0 ≤ C 0 := le_rfl
  obtain ⟨a0,b0⟩ := h.2.2.2.1 j (by omega)
  obtain ⟨a1,b1⟩ := h.2.2.2.1 (j+1) hj
  unfold table
  linarith [common_step c (inf_le_inf a b), common_step a b, rank_complement a0,
    rank_complement b0, rank_complement a1, rank_complement b1]

theorem total_mass (h : Exact n A B C) :
    2 * (∑ i ∈ range n, ∑ j ∈ range n, cell (table A B C) i j) = finrank K V := by
  have r (i : ℕ) (hi : i ∈ range n) := row_total h i (mem_range.mp hi)
  rw [sum_congr rfl r, sum_range_sub' (fun i => rank (C i)) n]
  have z : rank (C n) = 0 := by simp [rank,h.2.2.2.2.2.2.2]
  linarith [central_half h]

end FlagRanks
