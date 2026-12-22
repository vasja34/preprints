module

public import Borrowing.UniformCopy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Unit cells on the rank half-line. Each positive integer belongs to the cell on its left. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set
variable {n q : ℕ} {x : ℝ}

def cellIndex (x : ℝ) := ⌈x⌉₊ - 1
def rankCell (i : ℕ) := Ioc (i:ℝ) (i+1)
def cellStep (u : Fin n → ℝ) (x : ℝ) :=
  if 0 < x then extended u (cellIndex x) else 0

theorem index_spec (hx : 0 < x) : x ∈ rankCell (cellIndex x) := by
  have hp := Nat.ceil_pos.mpr hx
  constructor
  · exact Nat.lt_ceil.mp (by unfold cellIndex; omega)
  · rw [← Nat.cast_add_one]
    exact Nat.ceil_le.mp (by unfold cellIndex; omega)

theorem index_eq {i : ℕ} (hx : x ∈ rankCell i) : cellIndex x = i := by
  have ht := hx.2
  rw [← Nat.cast_add_one] at ht
  have h1 := Nat.ceil_le.mpr ht
  have h2 := Nat.lt_ceil.mpr hx.1
  unfold cellIndex
  omega

theorem index_div (hx : 0 < x) (hq : 0 < q) :
    cellIndex (x/q) = cellIndex x / q := by
  have hp : (0:ℝ) < q := by positivity
  obtain ⟨hl,hu⟩ := index_spec hx
  apply index_eq
  constructor
  · rw [lt_div_iff₀ hp,← Nat.cast_mul]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) hl
  rw [div_le_iff₀ hp,← Nat.cast_add_one,← Nat.cast_mul]
  apply hu.trans
  rw [← Nat.cast_add_one,Nat.cast_le,Nat.succ_mul]
  exact Nat.lt_div_mul_add hq

theorem step_at (u : Fin n → ℝ) (i : Fin n) (hx : x ∈ rankCell i) :
    cellStep u x = u i := by
  have hp := (Nat.cast_nonneg (α:=ℝ) i.val).trans_lt hx.1
  rw [cellStep,ite_eq_left hp,index_eq hx,extended_at]

theorem step_sub (u v : Fin n → ℝ) (x : ℝ) :
    cellStep (fun i => u i-v i) x = cellStep u x-cellStep v x := by
  unfold cellStep extended
  split_ifs <;> simp

theorem step_apply (u : Fin n → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) (x : ℝ) :
    cellStep (fun i => f (u i)) x = f (cellStep u x) := by
  unfold cellStep extended
  split_ifs <;> simp [hf]

theorem cell_expand (u : Fin n → ℝ) (x : ℝ) :
    cellStep u x = ∑ i : Fin n, (rankCell i).indicator (fun _ => u i) x := by
  by_cases hx : 0 < x
  · by_cases hn : cellIndex x < n
    · let i : Fin n := ⟨cellIndex x,hn⟩
      have he : x ∈ rankCell i := index_spec hx
      rw [step_at u i he,Finset.sum_eq_single i,indicator_of_mem he]
      · intro j _ hj
        exact (indicator_of_notMem
          (fun ht => hj (Fin.ext (index_eq (i:=j.val) ht).symm)) _)
      simp
    rw [cellStep,ite_eq_left hx,extended_off _ (not_lt.mp hn)]
    symm
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
      (fun ht => hn ((index_eq (i:=i.val) ht).trans_lt i.isLt)) _
  rw [cellStep,ite_eq_right hx]
  symm
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
    (fun ht : x ∈ rankCell i => hx ((Nat.cast_nonneg (α:=ℝ) i.val).trans_lt ht.1)) _

theorem step_nonneg {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (x : ℝ) : 0 ≤ cellStep u x := by
  unfold cellStep extended
  split_ifs <;> first | exact hu _ | exact le_rfl

theorem step_antitone (w : Catalyst n) (hw : Antitone w) :
    AntitoneOn (cellStep w) (Ioi 0) := by
  intro x hx y hy hxy
  rw [cellStep,cellStep,ite_eq_left (show 0 < x from hx),ite_eq_left (show 0 < y from hy)]
  exact extended_monotone w.nonneg hw (Nat.sub_le_sub_right (Nat.ceil_mono hxy) _)

end Borrowing
